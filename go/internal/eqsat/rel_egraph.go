// Package eqsat implements BPFCert's versioned flow-sensitive EqSat-AI relational
// e-graph (arXiv:2612.00698) over wrap-free pointer & scalar affine offsets.
//
// Core invariant (Wall H3): relational pointer-offset congruence `r_hi = r_base + delta`
// is NEVER promoted across a packet bounds check `r_hi <= data_end` unless `NoWrap == true`
// (proving `r_base + delta < 2^64`).
//
// Zero external dependencies (Go stdlib only).
// SPDX-License-Identifier: MIT
package eqsat

import "maps"

// MaxSafePacketOffset bounds verified linear packet header arithmetic well below 2^64
// so wrap-around modulo 2^64 is mathematically impossible (matching Linux kernel MAX_PACKET_OFF = 0xFFFF).
const MaxSafePacketOffset int64 = 0xFFFF

// DerivationStep records a single certified affine hop `dst = src + delta` for Lean emission.
type DerivationStep struct {
	PC    int   `json:"pc"`
	Delta int64 `json:"delta"`
}

// Node represents a versioned symbolic value inside the flow-sensitive e-graph.
type Node struct {
	ID        int
	Root      int   // canonical e-class root (base pointer or root scalar)
	Offset    int64 // value(ID) = value(Root) + Offset
	NoWrap    bool  // true iff value(Root) + Offset < 2^64 is certified wrap-free
	IsPktBase bool  // true iff Root represents xdp_md.data
	IsPktEnd  bool  // true iff Root represents xdp_md.data_end
	Chain     []DerivationStep
}

// RelEGraph is a persistent/cloneable flow-sensitive affine congruence graph.
type RelEGraph struct {
	nodes         []Node
	regNode       [11]int       // current e-graph node ID per register R0..R10 (-1 = unbound)
	pktBound      map[int]int64 // rootID -> max verified wrap-free delta (`root + delta <= data_end`)
	pktBoundChain map[int][]DerivationStep
}

// NewRelEGraph constructs an empty versioned relational e-graph.
func NewRelEGraph() *RelEGraph {
	g := &RelEGraph{
		nodes:         make([]Node, 0, 32),
		pktBound:      make(map[int]int64, 4),
		pktBoundChain: make(map[int][]DerivationStep, 4),
	}
	for i := range g.regNode {
		g.regNode[i] = -1
	}
	return g
}

// Clone creates an independent flow-sensitive branch snapshot of the e-graph.
func (g *RelEGraph) Clone() *RelEGraph {
	c := &RelEGraph{
		nodes:         make([]Node, len(g.nodes)),
		regNode:       g.regNode,
		pktBound:      make(map[int]int64, len(g.pktBound)),
		pktBoundChain: make(map[int][]DerivationStep, len(g.pktBoundChain)),
	}
	for i, n := range g.nodes {
		if len(n.Chain) > 0 {
			n.Chain = append([]DerivationStep(nil), n.Chain...)
		}
		c.nodes[i] = n
	}
	maps.Copy(c.pktBound, g.pktBound)
	for k, ch := range g.pktBoundChain {
		c.pktBoundChain[k] = append([]DerivationStep(nil), ch...)
	}
	return c
}

// BindFreshRoot binds register reg to a fresh symbolic root node.
func (g *RelEGraph) BindFreshRoot(reg int, isPktBase, isPktEnd bool) int {
	id := len(g.nodes)
	g.nodes = append(g.nodes, Node{
		ID:        id,
		Root:      id,
		Offset:    0,
		NoWrap:    true,
		IsPktBase: isPktBase,
		IsPktEnd:  isPktEnd,
	})
	if reg >= 0 && reg < 11 {
		g.regNode[reg] = id
	}
	return id
}

// AssignAlias executes `MOV dst, src` by sharing the exact symbolic e-class node.
func (g *RelEGraph) AssignAlias(dst, src int) {
	if dst < 0 || dst >= 11 || src < 0 || src >= 11 {
		return
	}
	g.regNode[dst] = g.regNode[src]
}

// Unbind detaches register reg from any prior relational fact (e.g., overwritten by unknown op).
func (g *RelEGraph) Unbind(reg int) {
	if reg >= 0 && reg < 11 {
		g.regNode[reg] = -1
	}
}

// RegNode returns the node currently bound to reg, if any.
func (g *RelEGraph) RegNode(reg int) (Node, bool) {
	if reg < 0 || reg >= 11 {
		return Node{}, false
	}
	id := g.regNode[reg]
	if id < 0 || id >= len(g.nodes) {
		return Node{}, false
	}
	return g.nodes[id], true
}

// AddConstOffset models `dst = dst + delta` in the versioned e-graph, enforcing the
// `no_wrap` guard (Wall H3). If `noWrapAllowed` is false or cumulative offset exceeds
// `MaxSafePacketOffset` or goes negative, `NoWrap` is set to false.
func (g *RelEGraph) AddConstOffset(pc, dst int, delta int64, noWrapAllowed bool) {
	if dst < 0 || dst >= 11 {
		return
	}
	srcID := g.regNode[dst]
	if srcID < 0 || srcID >= len(g.nodes) {
		g.BindFreshRoot(dst, false, false)
		return
	}
	src := g.nodes[srcID]
	newOff := src.Offset + delta
	// Guard against 64-bit wrap-around: require monotonic non-negative offset <= MaxSafePacketOffset
	// and explicit caller wrap-safety permission.
	noWrap := src.NoWrap && noWrapAllowed && delta >= 0 && newOff >= 0 && newOff <= MaxSafePacketOffset
	var chain []DerivationStep
	if noWrap {
		chain = make([]DerivationStep, len(src.Chain)+1)
		copy(chain, src.Chain)
		chain[len(src.Chain)] = DerivationStep{PC: pc, Delta: delta}
	}
	id := len(g.nodes)
	g.nodes = append(g.nodes, Node{
		ID:        id,
		Root:      src.Root,
		Offset:    newOff,
		NoWrap:    noWrap,
		IsPktBase: src.IsPktBase,
		IsPktEnd:  src.IsPktEnd,
		Chain:     chain,
	})
	g.regNode[dst] = id
}

// AddUnknownOffset models `dst = dst + var_scalar` where wrap-around cannot be excluded:
// explicitly marks `NoWrap = false` so Wall H3 refuses any subsequent bounds promotion!
func (g *RelEGraph) AddUnknownOffset(dst int) {
	if dst < 0 || dst >= 11 {
		return
	}
	srcID := g.regNode[dst]
	if srcID < 0 || srcID >= len(g.nodes) {
		g.BindFreshRoot(dst, false, false)
		return
	}
	src := g.nodes[srcID]
	id := len(g.nodes)
	g.nodes = append(g.nodes, Node{
		ID:        id,
		Root:      src.Root,
		Offset:    src.Offset,
		NoWrap:    false, // Wall H3: wrap-around unproved -> NEVER promote!
		IsPktBase: src.IsPktBase,
		IsPktEnd:  src.IsPktEnd,
	})
	g.regNode[dst] = id
}

// RecordPacketUpperBound absorbs a verified branch guard `rHi <= rEnd`.
// Wall H3: ONLY updates pktBound[root] when rHi.IsPktBase, rEnd.IsPktEnd, AND rHi.NoWrap == true.
// Returns (promoted, rootVerifiedRange, failedNoWrap).
func (g *RelEGraph) RecordPacketUpperBound(rHi, rEnd int) (bool, int64, bool) {
	hiNode, okHi := g.RegNode(rHi)
	endNode, okEnd := g.RegNode(rEnd)
	if !okHi || !okEnd || !hiNode.IsPktBase || !endNode.IsPktEnd {
		return false, 0, false
	}
	if !hiNode.NoWrap {
		return false, 0, true
	}
	if hiNode.Offset > g.pktBound[hiNode.Root] {
		g.pktBound[hiNode.Root] = hiNode.Offset
		g.pktBoundChain[hiNode.Root] = append([]DerivationStep(nil), hiNode.Chain...)
	}
	return true, g.pktBound[hiNode.Root], false
}

// PacketAccessProof captures the EqSat-AI certification result for a packet load/store
// at `[baseReg + accessOff, baseReg + accessOff + accessSz)`.
type PacketAccessProof struct {
	Safe            bool
	NoWrapFailed    bool
	RootVerifiedMax int64
	RootAccessOff   int64
	AccessSz        int64
	BaseOffset      int64
	Chain           []DerivationStep
}

// CheckPacketAccess checks whether `[baseReg + accessOff, baseReg + accessOff + accessSz)`
// is provably inside `[pkt_base, pkt_end]` via EqSat-AI transitive offset congruence.
func (g *RelEGraph) CheckPacketAccess(baseReg int, accessOff, accessSz int64) PacketAccessProof {
	node, ok := g.RegNode(baseReg)
	if !ok || !node.IsPktBase {
		return PacketAccessProof{Safe: false}
	}
	if !node.NoWrap {
		return PacketAccessProof{
			Safe:            false,
			NoWrapFailed:    true,
			RootVerifiedMax: g.pktBound[node.Root],
			RootAccessOff:   node.Offset + accessOff,
			AccessSz:        accessSz,
			BaseOffset:      node.Offset,
		}
	}
	verifiedMax := g.pktBound[node.Root]
	rootOff := node.Offset + accessOff
	safe := accessSz > 0 && rootOff >= 0 && rootOff+accessSz <= verifiedMax && verifiedMax <= MaxSafePacketOffset
	return PacketAccessProof{
		Safe:            safe,
		NoWrapFailed:    false,
		RootVerifiedMax: verifiedMax,
		RootAccessOff:   rootOff,
		AccessSz:        accessSz,
		BaseOffset:      node.Offset,
		Chain:           append([]DerivationStep(nil), g.pktBoundChain[node.Root]...),
	}
}

// AliasedRegs returns all registers currently sharing the exact same symbolic node as reg.
func (g *RelEGraph) AliasedRegs(reg int) []int {
	if reg < 0 || reg >= 11 {
		return nil
	}
	id := g.regNode[reg]
	if id < 0 {
		return nil
	}
	var res []int
	for r := 0; r < 11; r++ {
		if r != reg && g.regNode[r] == id {
			res = append(res, r)
		}
	}
	return res
}
