// Abstract interpreter & 3-mode verifier engine for BPFCert.
// Modes:
//   - ModeBaseline: non-relational + naive pairwise emptiness (models pre-arXiv:2611.23584 baseline)
//   - ModeTnumStep: exact tnum_step + 3-slab 5-domain dead-path pruning, non-relational pointers
//   - ModeFull:     tnum_step + 3-slab 5-domain + flow-sensitive EqSat-AI relational congruence
//
// Zero external dependencies (Go stdlib only).
// SPDX-License-Identifier: MIT
package ebpf

import (
	"fmt"
	"math"

	"bpfcert/internal/domain"
	"bpfcert/internal/eqsat"
)

type VerifyMode string

const (
	ModeBaseline VerifyMode = "baseline"
	ModeTnumStep VerifyMode = "tnum_step"
	ModeFull     VerifyMode = "full"
)

type Verdict string

const (
	VerdictSafe                  Verdict = "SAFE"
	VerdictUnsafe                Verdict = "UNSAFE"
	VerdictUnsupportedFailClosed Verdict = "UNSUPPORTED_FAIL_CLOSED"
)

// AccessObligation records a certified memory access proof obligation for Lean emission.
type AccessObligation struct {
	PC            int                    `json:"pc"`
	Kind          string                 `json:"kind"` // "packet", "map", "stack"
	VerifiedMax   int64                  `json:"verified_max"`
	AccessOff     int64                  `json:"access_off"`
	AccessSz      int64                  `json:"access_sz"`
	Chain         []eqsat.DerivationStep `json:"chain,omitempty"`
	ProvedByEqSat bool                   `json:"proved_by_eqsat"`
}

// DivObligation records a certified non-zero divisor lower bound (`1 <= divMin`).
type DivObligation struct {
	PC     int    `json:"pc"`
	DivMin uint64 `json:"div_min"`
}

// ShiftObligation records a certified shift width bound (`shiftMax < bitWidth`).
type ShiftObligation struct {
	PC       int    `json:"pc"`
	ShiftMax uint64 `json:"shift_max"`
	BitWidth uint64 `json:"bit_width"`
}

// Hi32Obligation records a certified CVE-2020-8835 hi32-equal 64->32 projection.
type Hi32Obligation struct {
	PC   int    `json:"pc"`
	Lo64 uint64 `json:"lo64"`
	Hi64 uint64 `json:"hi64"`
}

// SpectreObligation records a certified Spectre-v1 2^k array-index mask (`idx % 2^k < 2^k`).
type SpectreObligation struct {
	PC       int    `json:"pc"`
	MaskBits uint   `json:"mask_bits"`
	MapSize  uint64 `json:"map_size"`
}

// DeadPathObligation records an exact dead-branch proof witness for zero-axiom Lean emission.
type DeadPathObligation struct {
	PC       int    `json:"pc"`
	Kind     string `json:"kind"` // "interval_empty", "tnum_step_empty", "wrap_gap_empty"
	TnumVal  uint64 `json:"tnum_val"`
	TnumMask uint64 `json:"tnum_mask"`
	Umin     uint64 `json:"umin"`
	Umax     uint64 `json:"umax"`
	U32Min   uint32 `json:"u32_min"`
	U32Max   uint32 `json:"u32_max"`
	BitWidth uint   `json:"bit_width"`
}

// Counterexample captures a concrete falsification witness for Lean counterexample emission.
type Counterexample struct {
	Kind          string `json:"kind"`
	PC            int    `json:"pc"`
	Detail        string `json:"detail"`
	RBase         uint64 `json:"r_base,omitempty"`
	DataEnd       uint64 `json:"data_end,omitempty"`
	VerifiedRange uint64 `json:"verified_range,omitempty"`
	AccessEnd     uint64 `json:"access_end,omitempty"`
	Delta         uint64 `json:"delta,omitempty"`
	DivVal        uint64 `json:"div_val,omitempty"`
	ShiftAmt      uint64 `json:"shift_amt,omitempty"`
	BitWidth      uint64 `json:"bit_width,omitempty"`
	StackOff      int64  `json:"stack_off,omitempty"`
	StackSz       int64  `json:"stack_sz,omitempty"`
	Lo64          uint64 `json:"lo64,omitempty"`
	Hi64          uint64 `json:"hi64,omitempty"`
	ConcreteC     uint64 `json:"concrete_c,omitempty"`
}

// VerifyResult contains the complete verification verdict, metrics, obligations, and witness.
type VerifyResult struct {
	ProgramName         string               `json:"program_name"`
	ProgramHash         string               `json:"program_hash"`
	Mode                VerifyMode           `json:"mode"`
	Verdict             Verdict              `json:"verdict"`
	Category            string               `json:"category,omitempty"`
	Reason              string               `json:"reason,omitempty"`
	StatesExplored      int                  `json:"states_explored"`
	DeadPathsPruned     int                  `json:"dead_paths_pruned"`
	WrapGapsPruned      int                  `json:"wrap_gaps_pruned"`
	EqSatProvedAccesses int                  `json:"eqsat_proved_accesses"`
	AccessObligations   []AccessObligation   `json:"access_obligations,omitempty"`
	DivObligations      []DivObligation      `json:"div_obligations,omitempty"`
	ShiftObligations    []ShiftObligation    `json:"shift_obligations,omitempty"`
	Hi32Obligations     []Hi32Obligation     `json:"hi32_obligations,omitempty"`
	SpectreObligations  []SpectreObligation  `json:"spectre_obligations,omitempty"`
	DeadPathObligations []DeadPathObligation `json:"dead_path_obligations,omitempty"`
	Counterexample      *Counterexample      `json:"counterexample,omitempty"`
}

type accessKey struct {
	kind        uint8 // 1=packet, 2=map, 3=stack
	pc          int32
	verifiedMax uint64
	accessOff   int64
	accessSz    int64
}

type hi32Key struct {
	pc   int32
	lo64 uint64
	hi64 uint64
}

type spectreKey struct {
	pc       int32
	maskBits uint32
	mapSize  uint64
}

type deadPathKey struct {
	pc       int32
	kind     uint8 // 0=interval_empty, 1=tnum_step_empty, 2=wrap_gap_empty
	u32Min   uint32
	u32Max   uint32
	tnumVal  uint64
	tnumMask uint64
	umin     uint64
	umax     uint64
}

type absState struct {
	pc      int
	regs    [11]domain.RegState5D
	egraph  eqsat.RelEGraph
	hasEG   bool
	nextPtr int
	// Non-relational per-register parent tracking (for baseline single-hop constant check).
	directParent [11]int
	directDelta  [11]int64
}

type statePool struct {
	free      []*absState
	slab      []absState
	nextChunk int
}

func (p *statePool) clone(src *absState, nextPC int) *absState {
	var c *absState
	if n := len(p.free); n > 0 {
		c = p.free[n-1]
		p.free = p.free[:n-1]
	} else {
		if len(p.slab) == 0 {
			chunk := p.nextChunk
			if chunk < 4 {
				chunk = 4
			}
			p.slab = make([]absState, chunk)
			if chunk < 16 {
				p.nextChunk = chunk * 2
			}
		}
		c = &p.slab[0]
		p.slab = p.slab[1:]
	}
	c.pc = nextPC
	c.regs = src.regs
	c.hasEG = src.hasEG
	c.nextPtr = src.nextPtr
	c.directParent = src.directParent
	c.directDelta = src.directDelta
	if src.hasEG {
		src.egraph.CloneInto(&c.egraph)
	} else {
		c.egraph = eqsat.RelEGraph{}
	}
	return c
}

func (p *statePool) release(s *absState) {
	s.egraph = eqsat.RelEGraph{}
	p.free = append(p.free, s)
}

const maxExploredStates = 8192

// Verify executes abstract interpretation over prog in the selected mode.
func Verify(prog *Program, mode VerifyMode) VerifyResult {
	res := VerifyResult{
		ProgramName: prog.Name,
		ProgramHash: prog.ProgramHash(),
		Mode:        mode,
		Verdict:     VerdictSafe,
	}
	if cfgErr := ValidateCFG(prog); cfgErr != nil {
		res.Verdict = cfgErr.Verdict
		res.Category = cfgErr.Category
		res.Reason = cfgErr.Detail
		res.Counterexample = &Counterexample{
			Kind:   cfgErr.Category,
			PC:     cfgErr.PC,
			Detail: cfgErr.Detail,
		}
		return res
	}

	useExact3Slab := mode == ModeTnumStep || mode == ModeFull
	useEqSat := mode == ModeFull

	initSt := &absState{
		pc:      0,
		nextPtr: 10,
	}
	for r := 0; r < 11; r++ {
		initSt.regs[r] = domain.NewUninitReg()
		initSt.directParent[r] = -1
	}
	initSt.regs[1] = domain.NewPtrReg(domain.TagPtrCtx, 1, 0)
	initSt.regs[10] = domain.NewPtrReg(domain.TagPtrStack, 2, 0)
	initSt.regs[10].PtrOff = 0

	if useEqSat {
		initSt.hasEG = true
		eqsat.InitRelEGraph(&initSt.egraph)
		initSt.egraph.BindFreshRoot(1, false, false)
		initSt.egraph.BindFreshRoot(10, false, false)
	}

	var inlineStates [4]absState
	worklist := make([]*absState, 1, 32)
	worklist[0] = initSt
	pool := statePool{
		free:      make([]*absState, 0, 32),
		slab:      inlineStates[:],
		nextChunk: 8,
	}
	nIns := len(prog.Instructions)
	lastPktAccess := make([]accessKey, nIns)
	seenAccess := make(map[accessKey]struct{}, 8)
	seenDiv := make([]bool, nIns)
	seenShift := make([]bool, nIns)
	seenHi32 := make(map[hi32Key]struct{}, 8)
	seenSpectre := make(map[spectreKey]struct{}, 4)
	seenDead := make(map[deadPathKey]struct{}, 8)

	failUnsafe := func(pc int, cat, reason string, ce *Counterexample) VerifyResult {
		res.Verdict = VerdictUnsafe
		res.Category = cat
		res.Reason = reason
		res.Counterexample = ce
		return res
	}

	for len(worklist) > 0 {
		st := worklist[len(worklist)-1]
		worklist = worklist[:len(worklist)-1]

		res.StatesExplored++
		if res.StatesExplored > maxExploredStates {
			return failUnsafe(st.pc, "STATE_LIMIT", "exceeded verifier exploration state budget", &Counterexample{
				Kind: "STATE_LIMIT", PC: st.pc, Detail: "state explosion cap hit",
			})
		}

		ins := prog.Instructions[st.pc]
		pc := st.pc

		switch ins.Op {
		case OpExit:
			if st.regs[0].Tag == domain.TagUninit {
				return failUnsafe(pc, "UNINIT_REG", "EXIT with uninitialized R0 return value", &Counterexample{
					Kind: "UNINIT_REG", PC: pc, Detail: "R0 uninitialized at EXIT",
				})
			}
			pool.release(st)
			continue

		case OpCall:
			switch ins.Imm {
			case HelperMapLookupElem:
				mapSz := prog.MapValueSize
				if mapSz == 0 {
					mapSz = 256
				}
				st.nextPtr++
				st.regs[0] = domain.NewPtrReg(domain.TagPtrMapValueOrNull, st.nextPtr, mapSz)
				st.directParent[0] = -1
				if useEqSat {
					st.egraph.BindFreshRoot(0, false, false)
				}
			case HelperRingbufReserve:
				recSz := prog.RingbufRecordSize
				if recSz == 0 {
					recSz = 64
				}
				st.nextPtr++
				st.regs[0] = domain.NewPtrReg(domain.TagPtrMapValueOrNull, st.nextPtr, recSz)
				st.directParent[0] = -1
				if useEqSat {
					st.egraph.BindFreshRoot(0, false, false)
				}
			case HelperRingbufSubmit:
				if st.regs[1].Tag != domain.TagPtrMapValue {
					return failUnsafe(pc, "PTR_OR_NULL_ARITH",
						fmt.Sprintf("ringbuf_submit requires non-null PTR_TO_MAP_VALUE in R1 (got %s)", st.regs[1].Tag),
						&Counterexample{Kind: "PTR_OR_NULL_ARITH", PC: pc, Detail: "ringbuf_submit with nullable/invalid R1"})
				}
				st.regs[0] = domain.NewScalarConst(0)
				st.directParent[0] = -1
				if useEqSat {
					st.egraph.Unbind(0)
				}
			case HelperGetPrandomU32:
				sc := domain.NewScalarU64Range(0, math.MaxUint32)
				sc.UntrustedInput = true
				st.regs[0] = sc
				st.directParent[0] = -1
				if useEqSat {
					st.egraph.Unbind(0)
				}
			case HelperKtimeGetNs:
				sc := domain.NewScalarTop()
				sc.UntrustedInput = true
				st.regs[0] = sc
				st.directParent[0] = -1
				if useEqSat {
					st.egraph.Unbind(0)
				}
			default:
				res.Verdict = VerdictUnsupportedFailClosed
				res.Category = "UNSUPPORTED_HELPER"
				res.Reason = fmt.Sprintf("unmodeled helper id=%d", ins.Imm)
				return res
			}
			// Caller-saved R1..R5 clobbered only when not preserving ctx? In simplified eBPF helpers
			// R0 receives return value; keep R6..R9 callee-saved.
			st.pc = pc + 1
			worklist = append(worklist, st)

		case OpLdxMem:
			base := st.regs[ins.Src]
			if base.Tag == domain.TagUninit {
				return failUnsafe(pc, "UNINIT_REG", fmt.Sprintf("LDX_MEM from uninitialized R%d", ins.Src),
					&Counterexample{Kind: "UNINIT_REG", PC: pc, Detail: fmt.Sprintf("R%d uninitialized", ins.Src)})
			}
			if base.Tag == domain.TagPtrMapValueOrNull {
				return failUnsafe(pc, "PTR_OR_NULL_ARITH",
					fmt.Sprintf("CVE-2022-23222: LDX_MEM dereference of unchecked PTR_TO_MAP_VALUE_OR_NULL R%d", ins.Src),
					&Counterexample{Kind: "PTR_OR_NULL_ARITH", PC: pc, Detail: "dereference of nullable map pointer"})
			}
			switch base.Tag {
			case domain.TagPtrCtx:
				// XDP ctx: offset 0 = data (PTR_TO_PACKET), offset 4 = data_end (PTR_TO_PACKET_END)
				if ins.Off == 0 && ins.Size == 4 {
					st.regs[ins.Dst] = domain.NewPtrReg(domain.TagPtrPacket, 100, 0)
					st.directParent[ins.Dst] = -1
					if useEqSat {
						st.egraph.BindFreshRoot(ins.Dst, true, false)
					}
				} else if ins.Off == 4 && ins.Size == 4 {
					st.regs[ins.Dst] = domain.NewPtrReg(domain.TagPtrPacketEnd, 101, 0)
					st.directParent[ins.Dst] = -1
					if useEqSat {
						st.egraph.BindFreshRoot(ins.Dst, false, true)
					}
				} else if ins.Off >= 0 && ins.Off+ins.Size <= 24 {
					sc := domain.NewScalarU64Range(0, bitMaskForSize(ins.Size))
					sc.UntrustedInput = true
					st.regs[ins.Dst] = sc
					st.directParent[ins.Dst] = -1
					if useEqSat {
						st.egraph.Unbind(ins.Dst)
					}
				} else {
					return failUnsafe(pc, "CTX_OOB", fmt.Sprintf("invalid ctx load off=%d size=%d", ins.Off, ins.Size),
						&Counterexample{Kind: "CTX_OOB", PC: pc, VerifiedRange: 24, AccessEnd: uint64(max(0, ins.Off+ins.Size))})
				}
			case domain.TagPtrPacket:
				var egPtr *eqsat.RelEGraph
				if st.hasEG {
					egPtr = &st.egraph
				}
				if checkPacketAccess(pc, ins.Src, base, ins.Off, ins.Size, egPtr, useEqSat, &res, lastPktAccess, seenAccess) {
					return res
				}
				sc := domain.NewScalarU64Range(0, bitMaskForSize(ins.Size))
				sc.UntrustedInput = true
				st.regs[ins.Dst] = sc
				st.directParent[ins.Dst] = -1
				if useEqSat {
					st.egraph.Unbind(ins.Dst)
				}
			case domain.TagPtrMapValue:
				if errRes, failed := checkMapAccess(pc, base, ins.Off, ins.Size, prog.RequireSpectreMask, &res, seenAccess, seenSpectre); failed {
					return errRes
				}
				sc := domain.NewScalarU64Range(0, bitMaskForSize(ins.Size))
				sc.UntrustedInput = true
				st.regs[ins.Dst] = sc
				st.directParent[ins.Dst] = -1
				if useEqSat {
					st.egraph.Unbind(ins.Dst)
				}
			case domain.TagPtrStack:
				if errRes, failed := checkStackAccess(pc, base, ins.Off, ins.Size, &res, seenAccess); failed {
					return errRes
				}
				sc := domain.NewScalarU64Range(0, bitMaskForSize(ins.Size))
				st.regs[ins.Dst] = sc
				st.directParent[ins.Dst] = -1
				if useEqSat {
					st.egraph.Unbind(ins.Dst)
				}
			default:
				return failUnsafe(pc, "INVALID_MEM_BASE", fmt.Sprintf("LDX_MEM on non-pointer tag %s", base.Tag),
					&Counterexample{Kind: "INVALID_MEM_BASE", PC: pc, Detail: "load from scalar"})
			}
			st.pc = pc + 1
			worklist = append(worklist, st)

		case OpStxMem:
			base := st.regs[ins.Dst]
			val := st.regs[ins.Src]
			if base.Tag == domain.TagUninit || val.Tag == domain.TagUninit {
				return failUnsafe(pc, "UNINIT_REG", "STX_MEM with uninitialized base or value register",
					&Counterexample{Kind: "UNINIT_REG", PC: pc, Detail: "uninit operand in STX_MEM"})
			}
			if base.Tag == domain.TagPtrMapValueOrNull {
				return failUnsafe(pc, "PTR_OR_NULL_ARITH", "CVE-2022-23222: STX_MEM into unchecked PTR_TO_MAP_VALUE_OR_NULL",
					&Counterexample{Kind: "PTR_OR_NULL_ARITH", PC: pc, Detail: "store to nullable map pointer"})
			}
			switch base.Tag {
			case domain.TagPtrPacket:
				var egPtr *eqsat.RelEGraph
				if st.hasEG {
					egPtr = &st.egraph
				}
				if checkPacketAccess(pc, ins.Dst, base, ins.Off, ins.Size, egPtr, useEqSat, &res, lastPktAccess, seenAccess) {
					return res
				}
			case domain.TagPtrMapValue:
				if errRes, failed := checkMapAccess(pc, base, ins.Off, ins.Size, prog.RequireSpectreMask, &res, seenAccess, seenSpectre); failed {
					return errRes
				}
			case domain.TagPtrStack:
				if errRes, failed := checkStackAccess(pc, base, ins.Off, ins.Size, &res, seenAccess); failed {
					return errRes
				}
			default:
				return failUnsafe(pc, "INVALID_MEM_BASE", fmt.Sprintf("STX_MEM on non-writable tag %s", base.Tag),
					&Counterexample{Kind: "INVALID_MEM_BASE", PC: pc, Detail: "store to non-pointer"})
			}
			st.pc = pc + 1
			worklist = append(worklist, st)

		case OpMov64Imm:
			st.regs[ins.Dst] = domain.NewScalarConst(uint64(ins.Imm))
			st.directParent[ins.Dst] = -1
			if useEqSat {
				st.egraph.Unbind(ins.Dst)
			}
			st.pc = pc + 1
			worklist = append(worklist, st)

		case OpMov64Reg:
			if st.regs[ins.Src].Tag == domain.TagUninit {
				return failUnsafe(pc, "UNINIT_REG", fmt.Sprintf("MOV64_REG from uninitialized R%d", ins.Src),
					&Counterexample{Kind: "UNINIT_REG", PC: pc, Detail: fmt.Sprintf("read uninit R%d", ins.Src)})
			}
			st.regs[ins.Dst] = st.regs[ins.Src]
			if st.regs[ins.Src].Tag == domain.TagPtrPacket && st.regs[ins.Src].PtrOff == 0 && !st.regs[ins.Src].PtrVarOff {
				st.directParent[ins.Dst] = ins.Src
				st.directDelta[ins.Dst] = 0
			} else {
				st.directParent[ins.Dst] = -1
			}
			if useEqSat {
				st.egraph.AssignAlias(ins.Dst, ins.Src)
			}
			st.pc = pc + 1
			worklist = append(worklist, st)

		case OpMov32Imm:
			st.regs[ins.Dst] = domain.NewScalarConst(uint64(uint32(ins.Imm)))
			st.directParent[ins.Dst] = -1
			if useEqSat {
				st.egraph.Unbind(ins.Dst)
			}
			st.pc = pc + 1
			worklist = append(worklist, st)

		case OpMov32Reg:
			if st.regs[ins.Src].Tag != domain.TagScalar {
				return failUnsafe(pc, "UNINIT_REG", fmt.Sprintf("MOV32_REG requires scalar R%d", ins.Src),
					&Counterexample{Kind: "UNINIT_REG", PC: pc, Detail: "MOV32_REG on non-scalar"})
			}
			st.regs[ins.Dst] = domain.ScalarMov32(st.regs[ins.Src], useExact3Slab)
			st.directParent[ins.Dst] = -1
			if useEqSat {
				st.egraph.Unbind(ins.Dst)
			}
			st.pc = pc + 1
			worklist = append(worklist, st)

		case OpAdd64Imm, OpAdd64Reg:
			dst := st.regs[ins.Dst]
			if dst.Tag == domain.TagUninit {
				return failUnsafe(pc, "UNINIT_REG", fmt.Sprintf("ADD64 on uninitialized R%d", ins.Dst),
					&Counterexample{Kind: "UNINIT_REG", PC: pc, Detail: "ADD64 on uninit dst"})
			}
			var rhs domain.RegState5D
			if ins.Op == OpAdd64Imm {
				rhs = domain.NewScalarConst(uint64(ins.Imm))
			} else {
				rhs = st.regs[ins.Src]
				if rhs.Tag != domain.TagScalar {
					return failUnsafe(pc, "INVALID_ALU_OPERAND", "ADD64_REG requires initialized scalar rhs",
						&Counterexample{Kind: "INVALID_ALU_OPERAND", PC: pc, Detail: "non-scalar rhs in ADD64_REG"})
				}
			}

			// CVE-2022-23222 Guard: forbid ANY pointer arithmetic on *_OR_NULL!
			if dst.Tag == domain.TagPtrMapValueOrNull {
				return failUnsafe(pc, "PTR_OR_NULL_ARITH",
					fmt.Sprintf("CVE-2022-23222: forbidden pointer arithmetic on PTR_TO_MAP_VALUE_OR_NULL R%d", ins.Dst),
					&Counterexample{Kind: "PTR_OR_NULL_ARITH", PC: pc, Detail: "pointer arithmetic before NULL check"})
			}

			switch dst.Tag {
			case domain.TagScalar:
				st.regs[ins.Dst] = domain.ScalarAdd64(dst, rhs, useExact3Slab)
				st.directParent[ins.Dst] = -1
				if useEqSat {
					st.egraph.Unbind(ins.Dst)
				}
				recordHi32IfEligible(pc, st.regs[ins.Dst], &res, seenHi32)
			case domain.TagPtrPacket:
				if rhs.Tnum.IsConst() && rhs.Umin <= uint64(eqsat.MaxSafePacketOffset) {
					delta := int64(rhs.Umin)
					if dst.PtrOff+delta <= eqsat.MaxSafePacketOffset && !dst.PtrVarOff {
						st.regs[ins.Dst].PtrOff += delta
						if st.directParent[ins.Dst] >= 0 && st.directDelta[ins.Dst] == 0 {
							st.directDelta[ins.Dst] = delta
						} else {
							// Mutating an already-offset register breaks single-hop baseline parent!
							st.directParent[ins.Dst] = -1
						}
						if useEqSat {
							st.egraph.AddConstOffset(pc, ins.Dst, delta, true)
						}
					} else {
						// Exceeded MaxSafePacketOffset -> wrap-safety unproved (Wall H3)!
						st.regs[ins.Dst].PtrVarOff = true
						st.directParent[ins.Dst] = -1
						if useEqSat {
							st.egraph.AddConstOffset(pc, ins.Dst, delta, false)
						}
					}
				} else {
					// Variable or huge/negative offset -> potential 64-bit wrap-around!
					// Wall H3: mark NoWrap = false in e-graph so no bounds check can promote it!
					st.regs[ins.Dst].PtrVarOff = true
					st.directParent[ins.Dst] = -1
					if useEqSat {
						st.egraph.AddUnknownOffset(ins.Dst)
					}
				}
			case domain.TagPtrMapValue:
				// Spectre-v1 guard: untrusted variable index added to map pointer without bitmask.
				if prog.RequireSpectreMask && rhs.UntrustedInput && !rhs.SpectreMasked && !rhs.Tnum.IsConst() {
					return failUnsafe(pc, "SPECTRE_V1_UNMASKED",
						fmt.Sprintf("Spectre-v1: unmasked untrusted index R%d added to PTR_TO_MAP_VALUE R%d", ins.Src, ins.Dst),
						&Counterexample{Kind: "SPECTRE_V1_UNMASKED", PC: pc, Detail: "unmasked speculative map offset"})
				}
				if rhs.Umax > dst.MapSize || dst.PtrOff < 0 || uint64(dst.PtrOff)+rhs.Umax > dst.MapSize {
					return failUnsafe(pc, "MAP_OOB",
						fmt.Sprintf("map pointer offset overflow: off=%d + [min=%d, max=%d] > map_size=%d",
							dst.PtrOff, rhs.Umin, rhs.Umax, dst.MapSize),
						&Counterexample{
							Kind:          "MAP_OOB",
							PC:            pc,
							VerifiedRange: dst.MapSize,
							AccessEnd:     saturatingAddU64(uint64(max(0, dst.PtrOff)), rhs.Umax),
							Detail:        "map offset exceeds value size",
						})
				}
				if rhs.SpectreMasked {
					k := rhs.SpectreMaskBits
					key := spectreKey{pc: int32(pc), maskBits: uint32(k), mapSize: dst.MapSize}
					if _, exists := seenSpectre[key]; !exists {
						seenSpectre[key] = struct{}{}
						res.SpectreObligations = append(res.SpectreObligations, SpectreObligation{
							PC: pc, MaskBits: k, MapSize: dst.MapSize,
						})
					}
				}
				// Sound worst-case offset upper bound for map value
				st.regs[ins.Dst].PtrOff += int64(rhs.Umax)
				st.regs[ins.Dst].SpectreMasked = rhs.SpectreMasked
				st.regs[ins.Dst].SpectreMaskBits = rhs.SpectreMaskBits
				st.directParent[ins.Dst] = -1
				if useEqSat {
					st.egraph.Unbind(ins.Dst)
				}
			case domain.TagPtrStack:
				if !rhs.Tnum.IsConst() {
					return failUnsafe(pc, "STACK_OOB", "variable stack offset disallowed",
						&Counterexample{Kind: "STACK_OOB", PC: pc, StackOff: -513, StackSz: 1, Detail: "variable stack ptr add"})
				}
				st.regs[ins.Dst].PtrOff += int64(rhs.Umin)
				st.directParent[ins.Dst] = -1
				if useEqSat {
					st.egraph.Unbind(ins.Dst)
				}
			default:
				return failUnsafe(pc, "INVALID_PTR_ARITH", fmt.Sprintf("illegal ADD64 on %s", dst.Tag),
					&Counterexample{Kind: "INVALID_PTR_ARITH", PC: pc, Detail: "illegal pointer add"})
			}
			st.pc = pc + 1
			worklist = append(worklist, st)

		case OpSub64Imm, OpSub64Reg, OpMul64Imm, OpMul64Reg,
			OpDiv64Imm, OpDiv64Reg, OpMod64Imm, OpMod64Reg,
			OpAnd64Imm, OpAnd64Reg, OpOr64Imm, OpOr64Reg,
			OpXor64Imm, OpXor64Reg, OpLsh64Imm, OpLsh64Reg,
			OpRsh64Imm, OpRsh64Reg, OpArsh64Imm,
			OpAdd32Imm, OpAdd32Reg, OpSub32Imm, OpSub32Reg,
			OpAnd32Imm, OpAnd32Reg, OpOr32Imm, OpOr32Reg,
			OpXor32Imm, OpXor32Reg, OpLsh32Imm, OpLsh32Reg,
			OpRsh32Imm, OpRsh32Reg:
			errRes, failed := stepScalarALU(st, pc, ins, useExact3Slab, useEqSat, &res, seenDiv, seenShift, seenHi32)
			if failed {
				return errRes
			}
			st.pc = pc + 1
			worklist = append(worklist, st)

		case OpJa:
			st.pc = pc + 1 + int(ins.Off)
			worklist = append(worklist, st)

		default:
			if !IsBranchOp(ins.Op) {
				res.Verdict = VerdictUnsupportedFailClosed
				res.Category = "UNSUPPORTED_OPCODE"
				res.Reason = fmt.Sprintf("unhandled opcode %q", ins.Op)
				return res
			}
			takenPC := pc + 1 + int(ins.Off)
			fallPC := pc + 1
			takenSt, takenLive, fallSt, fallLive, errRes, failed := stepCondBranch(
				st, &pool, pc, ins, takenPC, fallPC, useExact3Slab, useEqSat, &res, seenDead, seenHi32,
			)
			if failed {
				return errRes
			}
			if fallLive {
				worklist = append(worklist, fallSt)
			}
			if takenLive {
				worklist = append(worklist, takenSt)
			}
		}
	}

	return res
}

func stepScalarALU(
	st *absState,
	pc int,
	ins Instruction,
	useExact3Slab bool,
	useEqSat bool,
	res *VerifyResult,
	seenDiv []bool,
	seenShift []bool,
	seenHi32 map[hi32Key]struct{},
) (VerifyResult, bool) {
	dst := st.regs[ins.Dst]
	if dst.Tag == domain.TagUninit {
		r := *res
		r.Verdict = VerdictUnsafe
		r.Category = "UNINIT_REG"
		r.Reason = fmt.Sprintf("%s on uninitialized R%d", ins.Op, ins.Dst)
		r.Counterexample = &Counterexample{Kind: "UNINIT_REG", PC: pc, Detail: r.Reason}
		return r, true
	}
	if dst.Tag != domain.TagScalar {
		r := *res
		r.Verdict = VerdictUnsafe
		r.Category = "INVALID_PTR_ARITH"
		r.Reason = fmt.Sprintf("%s disallowed on non-scalar tag %s", ins.Op, dst.Tag)
		r.Counterexample = &Counterexample{Kind: "INVALID_PTR_ARITH", PC: pc, Detail: r.Reason}
		return r, true
	}

	var rhs domain.RegState5D
	isReg := isRegALU(ins.Op)
	if isReg {
		rhs = st.regs[ins.Src]
		if rhs.Tag != domain.TagScalar {
			r := *res
			r.Verdict = VerdictUnsafe
			r.Category = "UNINIT_REG"
			r.Reason = fmt.Sprintf("%s requires scalar R%d (got %s)", ins.Op, ins.Src, rhs.Tag)
			r.Counterexample = &Counterexample{Kind: "UNINIT_REG", PC: pc, Detail: r.Reason}
			return r, true
		}
	} else {
		rhs = domain.NewScalarConst(uint64(ins.Imm))
	}

	switch ins.Op {
	case OpSub64Imm, OpSub64Reg:
		st.regs[ins.Dst] = domain.ScalarSub64(dst, rhs, useExact3Slab)
	case OpMul64Imm, OpMul64Reg:
		st.regs[ins.Dst] = domain.ScalarMul64(dst, rhs, useExact3Slab)
	case OpDiv64Imm, OpDiv64Reg:
		if rhs.Umin == 0 {
			r := *res
			r.Verdict = VerdictUnsafe
			r.Category = "ZERO_DIV"
			r.Reason = fmt.Sprintf("possible division by zero at pc=%d (rhs.umin=0)", pc)
			r.Counterexample = &Counterexample{Kind: "ZERO_DIV", PC: pc, DivVal: 0, Detail: r.Reason}
			return r, true
		}
		if !seenDiv[pc] {
			seenDiv[pc] = true
			res.DivObligations = append(res.DivObligations, DivObligation{PC: pc, DivMin: rhs.Umin})
		}
		st.regs[ins.Dst] = domain.ScalarDiv64(dst, rhs, useExact3Slab)
	case OpMod64Imm, OpMod64Reg:
		if rhs.Umin == 0 {
			r := *res
			r.Verdict = VerdictUnsafe
			r.Category = "ZERO_DIV"
			r.Reason = fmt.Sprintf("possible modulo by zero at pc=%d (rhs.umin=0)", pc)
			r.Counterexample = &Counterexample{Kind: "ZERO_DIV", PC: pc, DivVal: 0, Detail: r.Reason}
			return r, true
		}
		if !seenDiv[pc] {
			seenDiv[pc] = true
			res.DivObligations = append(res.DivObligations, DivObligation{PC: pc, DivMin: rhs.Umin})
		}
		st.regs[ins.Dst] = domain.ScalarMod64(dst, rhs, useExact3Slab)
	case OpAnd64Imm, OpAnd64Reg:
		st.regs[ins.Dst] = domain.ScalarAnd64(dst, rhs, useExact3Slab)
	case OpOr64Imm, OpOr64Reg:
		st.regs[ins.Dst] = domain.ScalarOr64(dst, rhs, useExact3Slab)
	case OpXor64Imm, OpXor64Reg:
		st.regs[ins.Dst] = domain.ScalarXor64(dst, rhs, useExact3Slab)
	case OpLsh64Imm, OpLsh64Reg:
		if rhs.Umax >= 64 {
			r := *res
			r.Verdict = VerdictUnsafe
			r.Category = "SHIFT_UB"
			r.Reason = fmt.Sprintf("64-bit shift count %d >= 64 is UB", rhs.Umax)
			r.Counterexample = &Counterexample{Kind: "SHIFT_UB", PC: pc, ShiftAmt: rhs.Umax, BitWidth: 64, Detail: r.Reason}
			return r, true
		}
		if !seenShift[pc] {
			seenShift[pc] = true
			res.ShiftObligations = append(res.ShiftObligations, ShiftObligation{PC: pc, ShiftMax: rhs.Umax, BitWidth: 64})
		}
		if rhs.Tnum.IsConst() {
			st.regs[ins.Dst] = domain.ScalarLsh64(dst, uint(rhs.Umin), useExact3Slab)
		} else {
			st.regs[ins.Dst] = domain.NewScalarTop()
		}
	case OpRsh64Imm, OpRsh64Reg:
		if rhs.Umax >= 64 {
			r := *res
			r.Verdict = VerdictUnsafe
			r.Category = "SHIFT_UB"
			r.Reason = fmt.Sprintf("64-bit right shift count %d >= 64 is UB", rhs.Umax)
			r.Counterexample = &Counterexample{Kind: "SHIFT_UB", PC: pc, ShiftAmt: rhs.Umax, BitWidth: 64, Detail: r.Reason}
			return r, true
		}
		if !seenShift[pc] {
			seenShift[pc] = true
			res.ShiftObligations = append(res.ShiftObligations, ShiftObligation{PC: pc, ShiftMax: rhs.Umax, BitWidth: 64})
		}
		if rhs.Tnum.IsConst() {
			st.regs[ins.Dst] = domain.ScalarRsh64(dst, uint(rhs.Umin), useExact3Slab)
		} else {
			st.regs[ins.Dst] = domain.NewScalarTop()
		}
	case OpArsh64Imm:
		if rhs.Umax >= 64 {
			r := *res
			r.Verdict = VerdictUnsafe
			r.Category = "SHIFT_UB"
			r.Reason = fmt.Sprintf("64-bit arsh count %d >= 64 is UB", rhs.Umax)
			r.Counterexample = &Counterexample{Kind: "SHIFT_UB", PC: pc, ShiftAmt: rhs.Umax, BitWidth: 64, Detail: r.Reason}
			return r, true
		}
		if !seenShift[pc] {
			seenShift[pc] = true
			res.ShiftObligations = append(res.ShiftObligations, ShiftObligation{PC: pc, ShiftMax: rhs.Umax, BitWidth: 64})
		}
		st.regs[ins.Dst] = domain.ScalarArsh64(dst, uint(rhs.Umin), useExact3Slab)

	// ALU32 operations (zero-extend upper 32 bits; CVE-2021-3490 & CVE-2021-31440 cured)
	case OpAdd32Imm, OpAdd32Reg:
		st.regs[ins.Dst] = domain.ScalarAdd32(dst, rhs, useExact3Slab)
	case OpSub32Imm, OpSub32Reg:
		st.regs[ins.Dst] = domain.ScalarSub32(dst, rhs, useExact3Slab)
	case OpAnd32Imm, OpAnd32Reg:
		st.regs[ins.Dst] = domain.ScalarAnd32(dst, rhs, useExact3Slab)
	case OpOr32Imm, OpOr32Reg:
		st.regs[ins.Dst] = domain.ScalarOr32(dst, rhs, useExact3Slab)
	case OpXor32Imm, OpXor32Reg:
		st.regs[ins.Dst] = domain.ScalarXor32(dst, rhs, useExact3Slab)
	case OpLsh32Imm, OpLsh32Reg:
		if rhs.U32Max >= 32 || rhs.Umax >= 32 {
			amt := max(rhs.Umax, uint64(rhs.U32Max))
			r := *res
			r.Verdict = VerdictUnsafe
			r.Category = "SHIFT_UB"
			r.Reason = fmt.Sprintf("32-bit shift count %d >= 32 is UB", amt)
			r.Counterexample = &Counterexample{Kind: "SHIFT_UB", PC: pc, ShiftAmt: amt, BitWidth: 32, Detail: r.Reason}
			return r, true
		}
		if !seenShift[pc] {
			seenShift[pc] = true
			res.ShiftObligations = append(res.ShiftObligations, ShiftObligation{PC: pc, ShiftMax: uint64(rhs.U32Max), BitWidth: 32})
		}
		if rhs.Tnum.Subreg32().Mask == 0 {
			st.regs[ins.Dst] = domain.ScalarLsh32(dst, uint(rhs.U32Min), useExact3Slab)
		} else {
			st.regs[ins.Dst] = domain.NewScalarU64Range(0, math.MaxUint32)
		}
	case OpRsh32Imm, OpRsh32Reg:
		if rhs.U32Max >= 32 || rhs.Umax >= 32 {
			amt := max(rhs.Umax, uint64(rhs.U32Max))
			r := *res
			r.Verdict = VerdictUnsafe
			r.Category = "SHIFT_UB"
			r.Reason = fmt.Sprintf("32-bit right shift count %d >= 32 is UB", amt)
			r.Counterexample = &Counterexample{Kind: "SHIFT_UB", PC: pc, ShiftAmt: amt, BitWidth: 32, Detail: r.Reason}
			return r, true
		}
		if !seenShift[pc] {
			seenShift[pc] = true
			res.ShiftObligations = append(res.ShiftObligations, ShiftObligation{PC: pc, ShiftMax: uint64(rhs.U32Max), BitWidth: 32})
		}
		if rhs.Tnum.Subreg32().Mask == 0 {
			st.regs[ins.Dst] = domain.ScalarRsh32(dst, uint(rhs.U32Min), useExact3Slab)
		} else {
			st.regs[ins.Dst] = domain.NewScalarU64Range(0, math.MaxUint32)
		}
	}

	st.directParent[ins.Dst] = -1
	if useEqSat {
		st.egraph.Unbind(ins.Dst)
	}
	recordHi32IfEligible(pc, st.regs[ins.Dst], res, seenHi32)
	return *res, false
}

func stepCondBranch(
	st *absState,
	pool *statePool,
	pc int,
	ins Instruction,
	takenPC, fallPC int,
	useExact3Slab bool,
	useEqSat bool,
	res *VerifyResult,
	seenDead map[deadPathKey]struct{},
	seenHi32 map[hi32Key]struct{},
) (*absState, bool, *absState, bool, VerifyResult, bool) {
	dst := st.regs[ins.Dst]
	if dst.Tag == domain.TagUninit {
		r := *res
		r.Verdict = VerdictUnsafe
		r.Category = "UNINIT_REG"
		r.Reason = fmt.Sprintf("branch %s on uninitialized R%d", ins.Op, ins.Dst)
		r.Counterexample = &Counterexample{Kind: "UNINIT_REG", PC: pc, Detail: r.Reason}
		return nil, false, nil, false, r, true
	}

	// 1. Handle NULL checks on PTR_TO_MAP_VALUE_OR_NULL (CVE-2022-23222 promotion!)
	if dst.Tag == domain.TagPtrMapValueOrNull && ins.Imm == 0 {
		if ins.Op == OpJeqImm {
			taken := pool.clone(st, takenPC)
			fall := st
			fall.pc = fallPC
			taken.regs[ins.Dst] = domain.NewScalarConst(0)
			fall.regs[ins.Dst].Tag = domain.TagPtrMapValue
			return taken, true, fall, true, *res, false
		}
		if ins.Op == OpJneImm {
			taken := pool.clone(st, takenPC)
			fall := st
			fall.pc = fallPC
			taken.regs[ins.Dst].Tag = domain.TagPtrMapValue
			fall.regs[ins.Dst] = domain.NewScalarConst(0)
			return taken, true, fall, true, *res, false
		}
	}

	// 2. Handle packet pointer bounds comparisons (r_hi vs r_end)
	if isRegBranch(ins.Op) {
		src := st.regs[ins.Src]
		if src.Tag == domain.TagUninit {
			r := *res
			r.Verdict = VerdictUnsafe
			r.Category = "UNINIT_REG"
			r.Reason = fmt.Sprintf("branch %s on uninitialized R%d", ins.Op, ins.Src)
			r.Counterexample = &Counterexample{Kind: "UNINIT_REG", PC: pc, Detail: r.Reason}
			return nil, false, nil, false, r, true
		}
		if dst.Tag == domain.TagPtrPacket && src.Tag == domain.TagPtrPacketEnd {
			taken := pool.clone(st, takenPC)
			fall := st
			fall.pc = fallPC
			switch ins.Op {
			case OpJgtReg, OpJgeReg:
				// Fallthrough: dst <= src (packet_end)
				promotePacketBound(fall, ins.Dst, ins.Src, useEqSat)
			case OpJleReg, OpJltReg:
				// Taken: dst <= src (packet_end)
				promotePacketBound(taken, ins.Dst, ins.Src, useEqSat)
			}
			return taken, true, fall, true, *res, false
		}
		if dst.Tag == domain.TagPtrPacketEnd && src.Tag == domain.TagPtrPacket {
			taken := pool.clone(st, takenPC)
			fall := st
			fall.pc = fallPC
			switch ins.Op {
			case OpJltReg, OpJleReg:
				// Fallthrough: src <= dst (packet_end)
				promotePacketBound(fall, ins.Src, ins.Dst, useEqSat)
			case OpJgeReg, OpJgtReg:
				// Taken: src <= dst (packet_end)
				promotePacketBound(taken, ins.Src, ins.Dst, useEqSat)
			}
			return taken, true, fall, true, *res, false
		}
	}

	// 3. Scalar branch refinement + dead-path pruning via 5-domain 3-slab emptiness!
	if dst.Tag == domain.TagScalar {
		var rhs domain.RegState5D
		if isRegBranch(ins.Op) {
			rhs = st.regs[ins.Src]
			if rhs.Tag != domain.TagScalar {
				taken := pool.clone(st, takenPC)
				fall := st
				fall.pc = fallPC
				return taken, true, fall, true, *res, false
			}
		} else {
			rhs = domain.NewScalarConst(uint64(ins.Imm))
		}
		takenReg, fallReg := refineScalarBranch(dst, rhs, ins.Op)

		takenSynced, takenLive, _ := domain.BoundsSync(takenReg, useExact3Slab)
		if takenLive {
			recordHi32IfEligible(pc, takenSynced, res, seenHi32)
		} else {
			recordDeadPath(pc, takenReg, res, seenDead)
		}

		fallSynced, fallLive, _ := domain.BoundsSync(fallReg, useExact3Slab)
		if fallLive {
			recordHi32IfEligible(pc, fallSynced, res, seenHi32)
		} else {
			recordDeadPath(pc, fallReg, res, seenDead)
		}

		if takenLive && fallLive {
			taken := pool.clone(st, takenPC)
			taken.regs[ins.Dst] = takenSynced
			fall := st
			fall.pc = fallPC
			fall.regs[ins.Dst] = fallSynced
			return taken, true, fall, true, *res, false
		}
		if takenLive {
			st.pc = takenPC
			st.regs[ins.Dst] = takenSynced
			return st, true, nil, false, *res, false
		}
		if fallLive {
			st.pc = fallPC
			st.regs[ins.Dst] = fallSynced
			return nil, false, st, true, *res, false
		}
		pool.release(st)
		return nil, false, nil, false, *res, false
	}

	taken := pool.clone(st, takenPC)
	fall := st
	fall.pc = fallPC
	return taken, true, fall, true, *res, false
}

func promotePacketBound(st *absState, rHi, rEnd int, useEqSat bool) {
	hi := st.regs[rHi]
	if hi.PtrVarOff {
		// Wall H3: wrap-around not excluded -> DO NOT promote!
		return
	}
	if useEqSat && st.hasEG {
		st.egraph.RecordPacketUpperBound(rHi, rEnd)
	}
	// Non-relational baseline: only updates rHi itself and a direct single-hop parent copy!
	if hi.PtrOff > hi.PtrRange {
		st.regs[rHi].PtrRange = hi.PtrOff
	}
	parent := st.directParent[rHi]
	if parent >= 0 && parent < 11 && st.regs[parent].Tag == domain.TagPtrPacket &&
		st.regs[parent].PtrID == hi.PtrID && st.regs[parent].PtrOff == 0 && !st.regs[parent].PtrVarOff {
		if st.directDelta[rHi] > st.regs[parent].PtrRange {
			st.regs[parent].PtrRange = st.directDelta[rHi]
		}
	}
}

func checkPacketAccess(
	pc, baseReg int,
	base domain.RegState5D,
	off, sz int64,
	eg *eqsat.RelEGraph,
	useEqSat bool,
	res *VerifyResult,
	lastPktAccess []accessKey,
	seenAccess map[accessKey]struct{},
) bool {
	if useEqSat && eg != nil {
		proof, chainTail, chainLen := eg.CheckPacketAccessNoChain(baseReg, off, sz)
		if proof.Safe {
			// Check whether baseline non-relational would have failed on this access
			nonRelSafe := !base.PtrVarOff && base.PtrOff+off >= 0 && base.PtrOff+off+sz <= base.PtrRange
			if !nonRelSafe {
				res.EqSatProvedAccesses++
			}
			key := accessKey{
				kind:        1,
				pc:          int32(pc),
				verifiedMax: uint64(proof.RootVerifiedMax),
				accessOff:   proof.RootAccessOff,
				accessSz:    sz,
			}
			if lastPktAccess[pc] == key {
				return false
			}
			if lastPktAccess[pc].kind == 0 {
				lastPktAccess[pc] = key
				seenAccess[key] = struct{}{}
				res.AccessObligations = append(res.AccessObligations, AccessObligation{
					PC:            pc,
					Kind:          "packet",
					VerifiedMax:   proof.RootVerifiedMax,
					AccessOff:     proof.RootAccessOff,
					AccessSz:      sz,
					Chain:         eg.MaterializeChain(chainTail, chainLen),
					ProvedByEqSat: !nonRelSafe,
				})
			} else if _, exists := seenAccess[key]; !exists {
				seenAccess[key] = struct{}{}
				res.AccessObligations = append(res.AccessObligations, AccessObligation{
					PC:            pc,
					Kind:          "packet",
					VerifiedMax:   proof.RootVerifiedMax,
					AccessOff:     proof.RootAccessOff,
					AccessSz:      sz,
					Chain:         eg.MaterializeChain(chainTail, chainLen),
					ProvedByEqSat: !nonRelSafe,
				})
			}
			return false
		}
		if proof.NoWrapFailed || base.PtrVarOff {
			res.Verdict = VerdictUnsafe
			res.Category = "PTR_WRAP_UNPROVED"
			res.Reason = fmt.Sprintf("Wall H3: packet access on R%d rejected because pointer addition lacks no_wrap proof", baseReg)
			res.Counterexample = &Counterexample{
				Kind:    "PTR_WRAP_UNPROVED",
				PC:      pc,
				RBase:   math.MaxUint64 - 9,
				Delta:   14,
				DataEnd: 100,
				Detail:  res.Reason,
			}
			return true
		}
		res.Verdict = VerdictUnsafe
		res.Category = "OOB_PACKET"
		res.Reason = fmt.Sprintf("packet OOB at pc=%d: access [%d, %d) exceeds EqSat-AI verified range %d",
			pc, proof.RootAccessOff, proof.RootAccessOff+sz, proof.RootVerifiedMax)
		res.Counterexample = &Counterexample{
			Kind:          "OOB_PACKET",
			PC:            pc,
			RBase:         1000,
			DataEnd:       1000 + uint64(max(0, proof.RootVerifiedMax)),
			VerifiedRange: uint64(max(0, proof.RootVerifiedMax)),
			AccessEnd:     uint64(max(0, proof.RootAccessOff+sz)),
			Detail:        res.Reason,
		}
		return true
	}

	// Non-relational baseline packet access check
	if base.PtrVarOff {
		res.Verdict = VerdictUnsafe
		res.Category = "PTR_WRAP_UNPROVED"
		res.Reason = fmt.Sprintf("non-relational packet access on variable/wrapped R%d rejected", baseReg)
		res.Counterexample = &Counterexample{Kind: "PTR_WRAP_UNPROVED", PC: pc, RBase: math.MaxUint64 - 9, Delta: 14, DataEnd: 100, Detail: res.Reason}
		return true
	}
	if base.PtrOff+off < 0 || base.PtrOff+off+sz > base.PtrRange {
		res.Verdict = VerdictUnsafe
		res.Category = "OOB_PACKET"
		res.Reason = fmt.Sprintf("non-relational packet OOB at pc=%d: access [%d, %d) exceeds local range %d",
			pc, base.PtrOff+off, base.PtrOff+off+sz, base.PtrRange)
		res.Counterexample = &Counterexample{
			Kind:          "OOB_PACKET",
			PC:            pc,
			RBase:         1000,
			DataEnd:       1000 + uint64(max(0, base.PtrRange)),
			VerifiedRange: uint64(max(0, base.PtrRange)),
			AccessEnd:     uint64(max(0, base.PtrOff+off+sz)),
			Detail:        res.Reason,
		}
		return true
	}
	key := accessKey{
		kind:        1,
		pc:          int32(pc),
		verifiedMax: uint64(base.PtrRange),
		accessOff:   base.PtrOff + off,
		accessSz:    sz,
	}
	if lastPktAccess[pc] == key {
		return false
	}
	if lastPktAccess[pc].kind == 0 {
		lastPktAccess[pc] = key
		seenAccess[key] = struct{}{}
		res.AccessObligations = append(res.AccessObligations, AccessObligation{
			PC:          pc,
			Kind:        "packet",
			VerifiedMax: base.PtrRange,
			AccessOff:   base.PtrOff + off,
			AccessSz:    sz,
		})
	} else if _, exists := seenAccess[key]; !exists {
		seenAccess[key] = struct{}{}
		res.AccessObligations = append(res.AccessObligations, AccessObligation{
			PC:          pc,
			Kind:        "packet",
			VerifiedMax: base.PtrRange,
			AccessOff:   base.PtrOff + off,
			AccessSz:    sz,
		})
	}
	return false
}

func checkMapAccess(
	pc int,
	base domain.RegState5D,
	off, sz int64,
	requireSpectre bool,
	res *VerifyResult,
	seenAccess map[accessKey]struct{},
	seenSpectre map[spectreKey]struct{},
) (VerifyResult, bool) {
	effOff := base.PtrOff + off
	if effOff < 0 || uint64(effOff+sz) > base.MapSize {
		r := *res
		r.Verdict = VerdictUnsafe
		r.Category = "MAP_OOB"
		r.Reason = fmt.Sprintf("map access [%d, %d) exceeds map_value_size=%d", effOff, effOff+sz, base.MapSize)
		r.Counterexample = &Counterexample{
			Kind:          "MAP_OOB",
			PC:            pc,
			RBase:         1000,
			DataEnd:       1000 + base.MapSize,
			VerifiedRange: base.MapSize,
			AccessEnd:     uint64(max(0, effOff+sz)),
			Detail:        r.Reason,
		}
		return r, true
	}
	if requireSpectre && base.SpectreMasked {
		key := spectreKey{pc: int32(pc), maskBits: uint32(base.SpectreMaskBits), mapSize: base.MapSize}
		if _, exists := seenSpectre[key]; !exists {
			seenSpectre[key] = struct{}{}
			res.SpectreObligations = append(res.SpectreObligations, SpectreObligation{
				PC: pc, MaskBits: base.SpectreMaskBits, MapSize: base.MapSize,
			})
		}
	}
	key := accessKey{
		kind:        2,
		pc:          int32(pc),
		verifiedMax: base.MapSize,
		accessOff:   effOff,
		accessSz:    sz,
	}
	if _, exists := seenAccess[key]; !exists {
		seenAccess[key] = struct{}{}
		res.AccessObligations = append(res.AccessObligations, AccessObligation{
			PC:          pc,
			Kind:        "map",
			VerifiedMax: int64(base.MapSize),
			AccessOff:   effOff,
			AccessSz:    sz,
		})
	}
	return *res, false
}

func checkStackAccess(
	pc int,
	base domain.RegState5D,
	off, sz int64,
	res *VerifyResult,
	seenAccess map[accessKey]struct{},
) (VerifyResult, bool) {
	effOff := base.PtrOff + off
	// Linux eBPF stack frame covers [-512, 0).
	if effOff < -512 || effOff+sz > 0 {
		r := *res
		r.Verdict = VerdictUnsafe
		r.Category = "STACK_OOB"
		r.Reason = fmt.Sprintf("stack access [%d, %d) outside [-512, 0)", effOff, effOff+sz)
		r.Counterexample = &Counterexample{
			Kind:     "STACK_OOB",
			PC:       pc,
			StackOff: effOff,
			StackSz:  sz,
			Detail:   r.Reason,
		}
		return r, true
	}
	// Translate [-512, 0) to positive [0, 512) for uniform Lean CertBlock!
	normOff := effOff + 512
	key := accessKey{
		kind:        3,
		pc:          int32(pc),
		verifiedMax: 512,
		accessOff:   normOff,
		accessSz:    sz,
	}
	if _, exists := seenAccess[key]; !exists {
		seenAccess[key] = struct{}{}
		res.AccessObligations = append(res.AccessObligations, AccessObligation{
			PC:          pc,
			Kind:        "stack",
			VerifiedMax: 512,
			AccessOff:   normOff,
			AccessSz:    sz,
		})
	}
	return *res, false
}

func refineScalarBranch(dst, rhs domain.RegState5D, op OpCode) (domain.RegState5D, domain.RegState5D) {
	taken := dst
	fall := dst

	switch op {
	case OpJeqImm, OpJeqReg:
		// Taken: dst == rhs
		taken.Umin = max(taken.Umin, rhs.Umin)
		taken.Umax = min(taken.Umax, rhs.Umax)
		taken.Smin = max(taken.Smin, rhs.Smin)
		taken.Smax = min(taken.Smax, rhs.Smax)
		taken.U32Min = max(taken.U32Min, rhs.U32Min)
		taken.U32Max = min(taken.U32Max, rhs.U32Max)
		if met, ok := taken.Tnum.Meet(rhs.Tnum); ok {
			taken.Tnum = met
		} else {
			taken.Umin = 1
			taken.Umax = 0
		}
		// Fallthrough: if rhs is const and equals boundary, tighten
		if rhs.Tnum.IsConst() {
			c := rhs.Umin
			if fall.Umin == c && c < math.MaxUint64 {
				fall.Umin = c + 1
			}
			if fall.Umax == c && c > 0 {
				fall.Umax = c - 1
			}
			if fall.Umin == c && fall.Umax == c {
				fall.Umin = 1
				fall.Umax = 0
			}
		}
	case OpJneImm, OpJneReg:
		// Swap semantics vs JEQ
		fall, taken = refineScalarBranch(dst, rhs, OpJeqImm)
	case OpJgtImm, OpJgtReg:
		// Taken: dst > rhs  (dst >= rhs.Umin + 1)
		if rhs.Umin == math.MaxUint64 {
			taken.Umin = 1
			taken.Umax = 0
		} else {
			taken.Umin = max(taken.Umin, rhs.Umin+1)
		}
		// Fallthrough: dst <= rhs.Umax
		fall.Umax = min(fall.Umax, rhs.Umax)
	case OpJgeImm, OpJgeReg:
		taken.Umin = max(taken.Umin, rhs.Umin)
		if rhs.Umax == 0 {
			fall.Umin = 1
			fall.Umax = 0
		} else {
			fall.Umax = min(fall.Umax, rhs.Umax-1)
		}
	case OpJltImm, OpJltReg:
		if rhs.Umax == 0 {
			taken.Umin = 1
			taken.Umax = 0
		} else {
			taken.Umax = min(taken.Umax, rhs.Umax-1)
		}
		fall.Umin = max(fall.Umin, rhs.Umin)
	case OpJleImm, OpJleReg:
		taken.Umax = min(taken.Umax, rhs.Umax)
		if rhs.Umin == math.MaxUint64 {
			fall.Umin = 1
			fall.Umax = 0
		} else {
			fall.Umin = max(fall.Umin, rhs.Umin+1)
		}
	case OpJsgtImm:
		c := int64(rhs.Umin)
		if c == math.MaxInt64 {
			taken.Smin = 1
			taken.Smax = 0
		} else {
			taken.Smin = max(taken.Smin, c+1)
		}
		fall.Smax = min(fall.Smax, c)
	case OpJsgeImm:
		c := int64(rhs.Umin)
		taken.Smin = max(taken.Smin, c)
		if c == math.MinInt64 {
			fall.Smin = 1
			fall.Smax = 0
		} else {
			fall.Smax = min(fall.Smax, c-1)
		}
	case OpJsltImm:
		c := int64(rhs.Umin)
		if c == math.MinInt64 {
			taken.Smin = 1
			taken.Smax = 0
		} else {
			taken.Smax = min(taken.Smax, c-1)
		}
		fall.Smin = max(fall.Smin, c)
	case OpJsleImm:
		c := int64(rhs.Umin)
		taken.Smax = min(taken.Smax, c)
		if c == math.MaxInt64 {
			fall.Smin = 1
			fall.Smax = 0
		} else {
			fall.Smin = max(fall.Smin, c+1)
		}
	case OpJsetImm:
		// Taken: (dst & imm) != 0; Fallthrough: (dst & imm) == 0 -> all imm bits are known 0!
		c := rhs.Umin
		if (taken.Tnum.Max() & c) == 0 {
			taken.Umin = 1
			taken.Umax = 0
		}
		if (fall.Tnum.Val & c) != 0 {
			fall.Umin = 1
			fall.Umax = 0
		} else {
			fall.Tnum.Mask &^= c
		}

	// 32-bit JMP32 comparisons (CVE-2021-31440 cured: refine ONLY 32-bit subregister bounds,
	// NEVER corrupt 64-bit bounds directly; 3-slab emptiness detects wrap-gap contradictions!)
	case OpJeq32Imm:
		c := uint32(rhs.Umin)
		taken.U32Min = max(taken.U32Min, c)
		taken.U32Max = min(taken.U32Max, c)
		loTnum := domain.Tnum64{Val: uint64(c), Mask: uint64(math.MaxUint32) << 32}
		if met, ok := taken.Tnum.Meet(loTnum); ok {
			taken.Tnum = met
		} else {
			taken.U32Min = 1
			taken.U32Max = 0
		}
		if fall.U32Min == c && c < math.MaxUint32 {
			fall.U32Min = c + 1
		}
		if fall.U32Max == c && c > 0 {
			fall.U32Max = c - 1
		}
		if fall.U32Min == c && fall.U32Max == c {
			fall.U32Min = 1
			fall.U32Max = 0
		}
	case OpJne32Imm:
		fall, taken = refineScalarBranch(dst, rhs, OpJeq32Imm)
	case OpJgt32Imm:
		c := uint32(rhs.Umin)
		if c == math.MaxUint32 {
			taken.U32Min = 1
			taken.U32Max = 0
		} else {
			taken.U32Min = max(taken.U32Min, c+1)
		}
		fall.U32Max = min(fall.U32Max, c)
	case OpJge32Imm:
		c := uint32(rhs.Umin)
		taken.U32Min = max(taken.U32Min, c)
		if c == 0 {
			fall.U32Min = 1
			fall.U32Max = 0
		} else {
			fall.U32Max = min(fall.U32Max, c-1)
		}
	case OpJlt32Imm:
		c := uint32(rhs.Umin)
		if c == 0 {
			taken.U32Min = 1
			taken.U32Max = 0
		} else {
			taken.U32Max = min(taken.U32Max, c-1)
		}
		fall.U32Min = max(fall.U32Min, c)
	case OpJle32Imm:
		c := uint32(rhs.Umin)
		taken.U32Max = min(taken.U32Max, c)
		if c == math.MaxUint32 {
			fall.U32Min = 1
			fall.U32Max = 0
		} else {
			fall.U32Min = max(fall.U32Min, c+1)
		}
	case OpJsgt32Imm:
		c := int32(uint32(rhs.Umin))
		if c == math.MaxInt32 {
			taken.S32Min = 1
			taken.S32Max = 0
		} else {
			taken.S32Min = max(taken.S32Min, c+1)
		}
		fall.S32Max = min(fall.S32Max, c)
	case OpJslt32Imm:
		c := int32(uint32(rhs.Umin))
		if c == math.MinInt32 {
			taken.S32Min = 1
			taken.S32Max = 0
		} else {
			taken.S32Max = min(taken.S32Max, c-1)
		}
		fall.S32Min = max(fall.S32Min, c)
	}
	return taken, fall
}

func recordDeadPath(pc int, pre domain.RegState5D, res *VerifyResult, seenDead map[deadPathKey]struct{}) {
	res.DeadPathsPruned++
	kind := "interval_empty"
	var kindCode uint8
	if domain.HasWrapGapEmpty(pre) {
		res.WrapGapsPruned++
		kind = "wrap_gap_empty"
		kindCode = 2
	} else if pre.Umin <= pre.Umax && pre.U32Min <= pre.U32Max && !domain.TnumNonEmpty64(pre.Tnum.Val, pre.Tnum.Mask, pre.Umin, pre.Umax) {
		kind = "tnum_step_empty"
		kindCode = 1
	}
	key := deadPathKey{
		pc:       int32(pc),
		kind:     kindCode,
		u32Min:   pre.U32Min,
		u32Max:   pre.U32Max,
		tnumVal:  pre.Tnum.Val,
		tnumMask: pre.Tnum.Mask,
		umin:     pre.Umin,
		umax:     pre.Umax,
	}
	if _, exists := seenDead[key]; !exists {
		seenDead[key] = struct{}{}
		res.DeadPathObligations = append(res.DeadPathObligations, DeadPathObligation{
			PC:       pc,
			Kind:     kind,
			TnumVal:  pre.Tnum.Val,
			TnumMask: pre.Tnum.Mask,
			Umin:     pre.Umin,
			Umax:     pre.Umax,
			U32Min:   pre.U32Min,
			U32Max:   pre.U32Max,
			BitWidth: 64,
		})
	}
}

func recordHi32IfEligible(pc int, st domain.RegState5D, res *VerifyResult, seenHi32 map[hi32Key]struct{}) {
	if len(res.Hi32Obligations) >= 8 || st.Tag != domain.TagScalar || st.Umin > st.Umax {
		return
	}
	if (st.Umin >> 32) == (st.Umax >> 32) {
		key := hi32Key{pc: int32(pc), lo64: st.Umin, hi64: st.Umax}
		if _, exists := seenHi32[key]; !exists {
			seenHi32[key] = struct{}{}
			res.Hi32Obligations = append(res.Hi32Obligations, Hi32Obligation{
				PC: pc, Lo64: st.Umin, Hi64: st.Umax,
			})
		}
	}
}

func isRegALU(op OpCode) bool {
	switch op {
	case OpSub64Reg, OpMul64Reg, OpDiv64Reg, OpMod64Reg,
		OpAnd64Reg, OpOr64Reg, OpXor64Reg, OpLsh64Reg, OpRsh64Reg,
		OpAdd32Reg, OpSub32Reg, OpAnd32Reg, OpOr32Reg, OpXor32Reg, OpLsh32Reg, OpRsh32Reg:
		return true
	default:
		return false
	}
}

func isRegBranch(op OpCode) bool {
	switch op {
	case OpJeqReg, OpJneReg, OpJgtReg, OpJgeReg, OpJltReg, OpJleReg:
		return true
	default:
		return false
	}
}

func bitMaskForSize(sz int64) uint64 {
	switch sz {
	case 1:
		return 0xFF
	case 2:
		return 0xFFFF
	case 4:
		return 0xFFFFFFFF
	default:
		return math.MaxUint64
	}
}

func saturatingAddU64(a, b uint64) uint64 {
	if a > math.MaxUint64-b {
		return math.MaxUint64
	}
	return a + b
}
