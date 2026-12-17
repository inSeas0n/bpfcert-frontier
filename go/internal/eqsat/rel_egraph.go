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

// stepNode is a persistent parent-linked derivation hop (strictly noscan, 16 B).
type stepNode struct {
	pc    int32
	prev  int32 // -1 = start of chain
	delta int64
}

// Node represents a versioned symbolic value inside the flow-sensitive e-graph.
// All fields are pointer-free (noscan) so the Go GC skips scanning node arenas.
type Node struct {
	ID        int
	Root      int   // canonical e-class root (base pointer or root scalar)
	Offset    int64 // value(ID) = value(Root) + Offset
	StepIdx   int32 // index into RelEGraph.steps (-1 = empty derivation chain)
	StepLen   int32 // length of derivation chain ending at StepIdx
	NoWrap    bool  // true iff value(Root) + Offset < 2^64 is certified wrap-free
	IsPktBase bool  // true iff Root represents xdp_md.data
	IsPktEnd  bool  // true iff Root represents xdp_md.data_end
}

// pktBoundEntry stores a verified packet upper bound for one root ID (strictly noscan, 24 B).
type pktBoundEntry struct {
	root      int32
	chainTail int32
	chainLen  int32
	_         int32
	maxOff    int64
}

// RelEGraph is a persistent/cloneable flow-sensitive affine congruence graph backed
// by append-only noscan arenas and O(1) copy-on-write 3-index slice snapshots.
type RelEGraph struct {
	nodes       []Node
	steps       []stepNode
	regNode     [11]int32 // current e-graph node ID per register R0..R10 (-1 = unbound)
	pktBounds   [4]pktBoundEntry
	pktBoundLen int32
	pktOverflow map[int]pktBoundEntry // allocated lazily only when > 4 distinct packet roots exist
}

var emptyRegNodes = [11]int32{-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1}

// InitRelEGraph initializes an existing RelEGraph value in place.
func InitRelEGraph(g *RelEGraph) {
	g.nodes = make([]Node, 0, 16)
	g.steps = make([]stepNode, 0, 16)
	g.regNode = emptyRegNodes
	g.pktBounds = [4]pktBoundEntry{}
	g.pktBoundLen = 0
	g.pktOverflow = nil
}

// NewRelEGraph constructs an empty versioned relational e-graph.
func NewRelEGraph() *RelEGraph {
	var g RelEGraph
	InitRelEGraph(&g)
	return &g
}

// CloneInto writes an independent O(1) copy-on-write branch snapshot of g into dst.
// Performs zero heap allocations when <= 4 packet roots exist.
func (g *RelEGraph) CloneInto(dst *RelEGraph) {
	*dst = *g
	// Clip slice capacities to lengths so subsequent appends on dst allocate a new
	// backing array without mutating any elements visible to g or sibling snapshots.
	n := len(g.nodes)
	dst.nodes = g.nodes[:n:n]
	m := len(g.steps)
	dst.steps = g.steps[:m:m]
	if g.pktOverflow != nil {
		dst.pktOverflow = make(map[int]pktBoundEntry, len(g.pktOverflow))
		maps.Copy(dst.pktOverflow, g.pktOverflow)
	}
}

// Clone creates an independent flow-sensitive branch snapshot of the e-graph.
func (g *RelEGraph) Clone() *RelEGraph {
	var c RelEGraph
	g.CloneInto(&c)
	return &c
}

func (g *RelEGraph) getPktBound(root int) (pktBoundEntry, bool) {
	r32 := int32(root)
	for i := int32(0); i < g.pktBoundLen; i++ {
		if g.pktBounds[i].root == r32 {
			return g.pktBounds[i], true
		}
	}
	if g.pktOverflow != nil {
		e, ok := g.pktOverflow[root]
		return e, ok
	}
	return pktBoundEntry{root: r32, chainTail: -1}, false
}

func (g *RelEGraph) setPktBound(entry pktBoundEntry) {
	for i := int32(0); i < g.pktBoundLen; i++ {
		if g.pktBounds[i].root == entry.root {
			g.pktBounds[i] = entry
			return
		}
	}
	if g.pktBoundLen < 4 {
		g.pktBounds[g.pktBoundLen] = entry
		g.pktBoundLen++
		return
	}
	if g.pktOverflow == nil {
		g.pktOverflow = make(map[int]pktBoundEntry, 4)
	}
	g.pktOverflow[int(entry.root)] = entry
}

// MaterializeChain reconstructs the chronological derivation slice ending at tail.
func (g *RelEGraph) MaterializeChain(tail, length int32) []DerivationStep {
	if tail < 0 || length <= 0 {
		return nil
	}
	chain := make([]DerivationStep, length)
	idx := tail
	for i := int(length) - 1; i >= 0; i-- {
		s := g.steps[idx]
		chain[i] = DerivationStep{PC: int(s.pc), Delta: s.delta}
		idx = s.prev
	}
	return chain
}

// NodeChain materializes the derivation chain attached to node n.
func (g *RelEGraph) NodeChain(n Node) []DerivationStep {
	return g.MaterializeChain(n.StepIdx, n.StepLen)
}

// BindFreshRoot binds register reg to a fresh symbolic root node.
func (g *RelEGraph) BindFreshRoot(reg int, isPktBase, isPktEnd bool) int {
	id := len(g.nodes)
	g.nodes = append(g.nodes, Node{
		ID:        id,
		Root:      id,
		Offset:    0,
		StepIdx:   -1,
		StepLen:   0,
		NoWrap:    true,
		IsPktBase: isPktBase,
		IsPktEnd:  isPktEnd,
	})
	if reg >= 0 && reg < 11 {
		g.regNode[reg] = int32(id)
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
	id := int(g.regNode[reg])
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
	srcID := int(g.regNode[dst])
	if srcID < 0 || srcID >= len(g.nodes) {
		g.BindFreshRoot(dst, false, false)
		return
	}
	src := g.nodes[srcID]
	newOff := src.Offset + delta
	// Guard against 64-bit wrap-around: require monotonic non-negative offset <= MaxSafePacketOffset
	// and explicit caller wrap-safety permission.
	noWrap := src.NoWrap && noWrapAllowed && delta >= 0 && newOff >= 0 && newOff <= MaxSafePacketOffset
	stepIdx := int32(-1)
	stepLen := int32(0)
	if noWrap {
		stepIdx = int32(len(g.steps))
		g.steps = append(g.steps, stepNode{pc: int32(pc), prev: src.StepIdx, delta: delta})
		stepLen = src.StepLen + 1
	}
	id := len(g.nodes)
	g.nodes = append(g.nodes, Node{
		ID:        id,
		Root:      src.Root,
		Offset:    newOff,
		StepIdx:   stepIdx,
		StepLen:   stepLen,
		NoWrap:    noWrap,
		IsPktBase: src.IsPktBase,
		IsPktEnd:  src.IsPktEnd,
	})
	g.regNode[dst] = int32(id)
}

// AddUnknownOffset models `dst = dst + var_scalar` where wrap-around cannot be excluded:
// explicitly marks `NoWrap = false` so Wall H3 refuses any subsequent bounds promotion!
func (g *RelEGraph) AddUnknownOffset(dst int) {
	if dst < 0 || dst >= 11 {
		return
	}
	srcID := int(g.regNode[dst])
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
		StepIdx:   -1,
		StepLen:   0,
		NoWrap:    false, // Wall H3: wrap-around unproved -> NEVER promote!
		IsPktBase: src.IsPktBase,
		IsPktEnd:  src.IsPktEnd,
	})
	g.regNode[dst] = int32(id)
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
	cur, _ := g.getPktBound(hiNode.Root)
	if hiNode.Offset > cur.maxOff {
		cur = pktBoundEntry{
			root:      int32(hiNode.Root),
			chainTail: hiNode.StepIdx,
			chainLen:  hiNode.StepLen,
			maxOff:    hiNode.Offset,
		}
		g.setPktBound(cur)
	}
	return true, cur.maxOff, false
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

// CheckPacketAccessNoChain verifies packet access safety without allocating the
// derivation chain slice. Callers can lazily call MaterializeChain(chainTail, chainLen)
// only when emitting a newly discovered proof obligation.
func (g *RelEGraph) CheckPacketAccessNoChain(baseReg int, accessOff, accessSz int64) (PacketAccessProof, int32, int32) {
	node, ok := g.RegNode(baseReg)
	if !ok || !node.IsPktBase {
		return PacketAccessProof{Safe: false}, -1, 0
	}
	bound, _ := g.getPktBound(node.Root)
	if !node.NoWrap {
		return PacketAccessProof{
			Safe:            false,
			NoWrapFailed:    true,
			RootVerifiedMax: bound.maxOff,
			RootAccessOff:   node.Offset + accessOff,
			AccessSz:        accessSz,
			BaseOffset:      node.Offset,
		}, -1, 0
	}
	verifiedMax := bound.maxOff
	rootOff := node.Offset + accessOff
	safe := accessSz > 0 && rootOff >= 0 && rootOff+accessSz <= verifiedMax && verifiedMax <= MaxSafePacketOffset
	return PacketAccessProof{
		Safe:            safe,
		NoWrapFailed:    false,
		RootVerifiedMax: verifiedMax,
		RootAccessOff:   rootOff,
		AccessSz:        accessSz,
		BaseOffset:      node.Offset,
	}, bound.chainTail, bound.chainLen
}

// CheckPacketAccess checks whether `[baseReg + accessOff, baseReg + accessOff + accessSz)`
// is provably inside `[pkt_base, pkt_end]` via EqSat-AI transitive offset congruence.
func (g *RelEGraph) CheckPacketAccess(baseReg int, accessOff, accessSz int64) PacketAccessProof {
	proof, tail, chainLen := g.CheckPacketAccessNoChain(baseReg, accessOff, accessSz)
	if tail >= 0 && chainLen > 0 {
		proof.Chain = g.MaterializeChain(tail, chainLen)
	}
	return proof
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
