// Package domain implements BPFCert's exact 5-domain Linux eBPF abstract register state
// (tnum x u64 x s64 x u32 x s32), O(1) TnumStep64/TnumStep32 (arXiv:2611.23584),
// exact 3-slab constructive joint emptiness (BPFCert.T2), and CVE-cured ALU64/ALU32 transfers.
//
// Zero external dependencies (Go stdlib only; builds cleanly under CGO_ENABLED=0).
// SPDX-License-Identifier: MIT
package domain

import (
	"math"
	"math/bits"
)

// =============================================================================
// 1. Tristate Bitvectors (Tnum64 & Tnum32) + Exact O(1) TnumStep
// =============================================================================

// Tnum64 represents a 64-bit tristate bitvector: Val holds known 1-bits and Mask holds
// unknown bits (invariant: Val & Mask == 0). Concretization: (x &^ Mask) == Val.
type Tnum64 struct {
	Val  uint64 `json:"val"`
	Mask uint64 `json:"mask"`
}

// Tnum32 represents a 32-bit tristate bitvector (invariant: Val & Mask == 0).
type Tnum32 struct {
	Val  uint32 `json:"val"`
	Mask uint32 `json:"mask"`
}

func Tnum64Top() Tnum64           { return Tnum64{Val: 0, Mask: ^uint64(0)} }
func Tnum64Const(x uint64) Tnum64 { return Tnum64{Val: x, Mask: 0} }
func Tnum32Top() Tnum32           { return Tnum32{Val: 0, Mask: ^uint32(0)} }
func Tnum32Const(x uint32) Tnum32 { return Tnum32{Val: x, Mask: 0} }

func (t Tnum64) WellFormed() bool       { return (t.Val & t.Mask) == 0 }
func (t Tnum64) Min() uint64            { return t.Val }
func (t Tnum64) Max() uint64            { return t.Val | t.Mask }
func (t Tnum64) Contains(x uint64) bool { return t.WellFormed() && (x&^t.Mask) == t.Val }
func (t Tnum64) IsConst() bool          { return t.WellFormed() && t.Mask == 0 }
func (t Tnum64) Subreg32() Tnum32       { return Tnum32{Val: uint32(t.Val), Mask: uint32(t.Mask)} }
func (t Tnum64) Hi32() Tnum32           { return Tnum32{Val: uint32(t.Val >> 32), Mask: uint32(t.Mask >> 32)} }
func (t Tnum32) WellFormed() bool       { return (t.Val & t.Mask) == 0 }
func (t Tnum32) Min() uint32            { return t.Val }
func (t Tnum32) Max() uint32            { return t.Val | t.Mask }
func (t Tnum32) Contains(x uint32) bool { return t.WellFormed() && (x&^t.Mask) == t.Val }
func (t Tnum32) ZeroExtend64() Tnum64   { return Tnum64{Val: uint64(t.Val), Mask: uint64(t.Mask)} }

// Meet computes the exact lattice meet of two well-formed 64-bit tnums.
func (t Tnum64) Meet(o Tnum64) (Tnum64, bool) {
	if !t.WellFormed() || !o.WellFormed() {
		return Tnum64{}, false
	}
	knownBoth := ^t.Mask & ^o.Mask
	if (t.Val & knownBoth) != (o.Val & knownBoth) {
		return Tnum64{}, false
	}
	m := t.Mask & o.Mask
	v := (t.Val | o.Val) &^ m
	return Tnum64{Val: v, Mask: m}, true
}

// Join computes the sound least upper bound of two well-formed 64-bit tnums.
func (t Tnum64) Join(o Tnum64) Tnum64 {
	if !t.WellFormed() || !o.WellFormed() {
		return Tnum64Top()
	}
	m := t.Mask | o.Mask | (t.Val ^ o.Val)
	return Tnum64{Val: t.Val &^ m, Mask: m}
}

// Tnum64FromRange computes the tightest 64-bit tnum over-approximating [lo, hi].
func Tnum64FromRange(lo, hi uint64) Tnum64 {
	if lo > hi {
		return Tnum64Top()
	}
	diff := lo ^ hi
	if diff == 0 {
		return Tnum64Const(lo)
	}
	k := uint(bits.Len64(diff))
	mask := (^uint64(0)) >> (64 - k)
	return Tnum64{Val: lo &^ mask, Mask: mask}
}

// Tnum32FromRange computes the tightest 32-bit tnum over-approximating [lo, hi].
func Tnum32FromRange(lo, hi uint32) Tnum32 {
	if lo > hi {
		return Tnum32Top()
	}
	diff := lo ^ hi
	if diff == 0 {
		return Tnum32Const(lo)
	}
	k := uint(bits.Len32(diff))
	mask := (^uint32(0)) >> (32 - k)
	return Tnum32{Val: lo &^ mask, Mask: mask}
}

// Certified Linux tnum transfers (matches Lean BPFCert.T1 & T3 and C++ reg_state_5d.hpp).
func TnumAdd64(a, b Tnum64) Tnum64 {
	if !a.WellFormed() || !b.WellFormed() {
		return Tnum64Top()
	}
	sm := a.Mask + b.Mask
	sv := a.Val + b.Val
	sigma := sm + sv
	chi := sigma ^ sv
	mu := chi | a.Mask | b.Mask
	return Tnum64{Val: sv &^ mu, Mask: mu}
}

func TnumSub64(a, b Tnum64) Tnum64 {
	if !a.WellFormed() || !b.WellFormed() {
		return Tnum64Top()
	}
	dv := a.Val - b.Val
	alpha := dv + a.Mask
	beta := dv - b.Mask
	chi := alpha ^ beta
	mu := chi | a.Mask | b.Mask
	return Tnum64{Val: dv &^ mu, Mask: mu}
}

func TnumAnd64(a, b Tnum64) Tnum64 {
	if !a.WellFormed() || !b.WellFormed() {
		return Tnum64Top()
	}
	alpha := a.Val | a.Mask
	beta := b.Val | b.Mask
	v := a.Val & b.Val
	return Tnum64{Val: v, Mask: alpha & beta &^ v}
}

func TnumOr64(a, b Tnum64) Tnum64 {
	if !a.WellFormed() || !b.WellFormed() {
		return Tnum64Top()
	}
	v := a.Val | b.Val
	return Tnum64{Val: v, Mask: (a.Mask | b.Mask) &^ v}
}

func TnumXor64(a, b Tnum64) Tnum64 {
	if !a.WellFormed() || !b.WellFormed() {
		return Tnum64Top()
	}
	mu := a.Mask | b.Mask
	return Tnum64{Val: (a.Val ^ b.Val) &^ mu, Mask: mu}
}

func TnumLsh64(a Tnum64, s uint) Tnum64 {
	if !a.WellFormed() || s >= 64 {
		return Tnum64Top()
	}
	return Tnum64{Val: a.Val << s, Mask: a.Mask << s}
}

func TnumRsh64(a Tnum64, s uint) Tnum64 {
	if !a.WellFormed() || s >= 64 {
		return Tnum64Top()
	}
	return Tnum64{Val: a.Val >> s, Mask: a.Mask >> s}
}

func TnumArsh64(a Tnum64, s uint) Tnum64 {
	if !a.WellFormed() || s >= 64 {
		return Tnum64Top()
	}
	return Tnum64{
		Val:  uint64(int64(a.Val) >> s),
		Mask: uint64(int64(a.Mask) >> s),
	}
}

func TnumAdd32(a, b Tnum32) Tnum32 {
	if !a.WellFormed() || !b.WellFormed() {
		return Tnum32Top()
	}
	sm := a.Mask + b.Mask
	sv := a.Val + b.Val
	sigma := sm + sv
	chi := sigma ^ sv
	mu := chi | a.Mask | b.Mask
	return Tnum32{Val: sv &^ mu, Mask: mu}
}

func TnumSub32(a, b Tnum32) Tnum32 {
	if !a.WellFormed() || !b.WellFormed() {
		return Tnum32Top()
	}
	dv := a.Val - b.Val
	alpha := dv + a.Mask
	beta := dv - b.Mask
	chi := alpha ^ beta
	mu := chi | a.Mask | b.Mask
	return Tnum32{Val: dv &^ mu, Mask: mu}
}

func TnumAnd32(a, b Tnum32) Tnum32 {
	if !a.WellFormed() || !b.WellFormed() {
		return Tnum32Top()
	}
	alpha := a.Val | a.Mask
	beta := b.Val | b.Mask
	v := a.Val & b.Val
	return Tnum32{Val: v, Mask: alpha & beta &^ v}
}

func TnumOr32(a, b Tnum32) Tnum32 {
	if !a.WellFormed() || !b.WellFormed() {
		return Tnum32Top()
	}
	v := a.Val | b.Val
	return Tnum32{Val: v, Mask: (a.Mask | b.Mask) &^ v}
}

func TnumXor32(a, b Tnum32) Tnum32 {
	if !a.WellFormed() || !b.WellFormed() {
		return Tnum32Top()
	}
	mu := a.Mask | b.Mask
	return Tnum32{Val: (a.Val ^ b.Val) &^ mu, Mask: mu}
}

func TnumLsh32(a Tnum32, s uint) Tnum32 {
	if !a.WellFormed() || s >= 32 {
		return Tnum32Top()
	}
	return Tnum32{Val: a.Val << s, Mask: a.Mask << s}
}

func TnumRsh32(a Tnum32, s uint) Tnum32 {
	if !a.WellFormed() || s >= 32 {
		return Tnum32Top()
	}
	return Tnum32{Val: a.Val >> s, Mask: a.Mask >> s}
}

func TnumArsh32(a Tnum32, s uint) Tnum32 {
	if !a.WellFormed() || s >= 32 {
		return Tnum32Top()
	}
	return Tnum32{
		Val:  uint32(int32(a.Val) >> s),
		Mask: uint32(int32(a.Mask) >> s),
	}
}

// TnumStep32 returns the smallest y >= lo in gamma(v, m) in O(1) loop-free bitwise ops,
// or (0, false) if (v & m) != 0 or lo > (v | m). Matches C++ tnum_step32_scalar & Lean T1.
func TnumStep32(v, m, lo uint32) (uint32, bool) {
	if (v&m) != 0 || lo > (v|m) {
		return 0, false
	}
	conflict := (lo ^ v) &^ m
	if conflict == 0 {
		return lo, true
	}
	b := uint32(0x80000000) >> uint(bits.LeadingZeros32(conflict))
	lowMask := (b - 1) | b
	hiM := m &^ lowMask
	if (v & b) != 0 {
		return (lo & hiM) | v, true
	}
	nextHi := ((lo | ^hiM) + 1) & hiM
	return nextHi | v, true
}

// TnumStep64 returns the smallest y >= lo in gamma(v, m) in O(1) loop-free bitwise ops,
// or (0, false) if (v & m) != 0 or lo > (v | m). Matches C++ tnum_step64_scalar & Lean T1.
func TnumStep64(v, m, lo uint64) (uint64, bool) {
	if (v&m) != 0 || lo > (v|m) {
		return 0, false
	}
	conflict := (lo ^ v) &^ m
	if conflict == 0 {
		return lo, true
	}
	b := uint64(0x8000000000000000) >> uint(bits.LeadingZeros64(conflict))
	lowMask := (b - 1) | b
	hiM := m &^ lowMask
	if (v & b) != 0 {
		return (lo & hiM) | v, true
	}
	nextHi := ((lo | ^hiM) + 1) & hiM
	return nextHi | v, true
}

func TnumNonEmpty32(v, m, lo, hi uint32) bool {
	if lo > hi {
		return false
	}
	y, ok := TnumStep32(v, m, lo)
	return ok && y <= hi
}

func TnumNonEmpty64(v, m, lo, hi uint64) bool {
	if lo > hi {
		return false
	}
	y, ok := TnumStep64(v, m, lo)
	return ok && y <= hi
}

// Box64_32Witness returns a constructive concrete 64-bit witness x in
// gamma_64(v, m) ∩ [A, B] with lo32(x) ∈ [a, b], or (0, false) if empty.
// Implements BPFCert.T2.box64_32_nonEmpty_iff with exact 3-slab factorization.
func Box64_32Witness(v, m, A, B uint64, a, b uint32) (uint64, bool) {
	if (v&m) != 0 || A > B || a > b {
		return 0, false
	}
	hv, hm := uint32(v>>32), uint32(m>>32)
	lv, lm := uint32(v), uint32(m)
	hA, lA := uint32(A>>32), uint32(A)
	hB, lB := uint32(B>>32), uint32(B)

	loStartA := max(lA, a)
	loEndB := min(lB, b)
	hAInH := (hA &^ hm) == hv

	if hA == hB {
		if !hAInH || loStartA > loEndB {
			return 0, false
		}
		if y, ok := TnumStep32(lv, lm, loStartA); ok && y <= loEndB {
			return (uint64(hA) << 32) | uint64(y), true
		}
		return 0, false
	}

	// Slab 1: hi32 == hA, lo32 ∈ [max(lA, a), b]
	if hAInH && loStartA <= b {
		if y, ok := TnumStep32(lv, lm, loStartA); ok && y <= b {
			return (uint64(hA) << 32) | uint64(y), true
		}
	}

	// Slab 2: hi32 ∈ [hA+1, hB-1], lo32 ∈ [a, b]
	if hA+1 < hB {
		if yh, okH := TnumStep32(hv, hm, hA+1); okH && yh <= hB-1 {
			if yl, okL := TnumStep32(lv, lm, a); okL && yl <= b {
				return (uint64(yh) << 32) | uint64(yl), true
			}
		}
	}

	// Slab 3: hi32 == hB, lo32 ∈ [a, min(lB, b)]
	hBInH := (hB &^ hm) == hv
	if hBInH && a <= loEndB {
		if y, ok := TnumStep32(lv, lm, a); ok && y <= loEndB {
			return (uint64(hB) << 32) | uint64(y), true
		}
	}
	return 0, false
}

func Box64_32NonEmpty(v, m, A, B uint64, a, b uint32) bool {
	_, ok := Box64_32Witness(v, m, A, B, a, b)
	return ok
}

// =============================================================================
// 2. Full 5-Domain eBPF Register State & CVE-Cured Reduced Product
// =============================================================================

type RegTag uint8

const (
	TagUninit RegTag = iota
	TagScalar
	TagPtrCtx
	TagPtrPacket
	TagPtrPacketEnd
	TagPtrMapValue
	TagPtrMapValueOrNull
	TagPtrStack
)

func (t RegTag) String() string {
	switch t {
	case TagUninit:
		return "UNINIT"
	case TagScalar:
		return "SCALAR"
	case TagPtrCtx:
		return "PTR_TO_CTX"
	case TagPtrPacket:
		return "PTR_TO_PACKET"
	case TagPtrPacketEnd:
		return "PTR_TO_PACKET_END"
	case TagPtrMapValue:
		return "PTR_TO_MAP_VALUE"
	case TagPtrMapValueOrNull:
		return "PTR_TO_MAP_VALUE_OR_NULL"
	case TagPtrStack:
		return "PTR_TO_STACK"
	default:
		return "UNKNOWN"
	}
}

// SafeForPtrArith enforces the CVE-2022-23222 *_OR_NULL guard (BPFCert.T3).
func (t RegTag) SafeForPtrArith() bool {
	return t == TagPtrPacket || t == TagPtrMapValue || t == TagPtrStack
}

// RegState5D captures the full Linux eBPF 5-domain abstract register state plus pointer metadata.
type RegState5D struct {
	Tag             RegTag `json:"tag"`
	Tnum            Tnum64 `json:"tnum"`
	Umin            uint64 `json:"umin"`
	Umax            uint64 `json:"umax"`
	Smin            int64  `json:"smin"`
	Smax            int64  `json:"smax"`
	U32Min          uint32 `json:"u32_min"`
	U32Max          uint32 `json:"u32_max"`
	S32Min          int32  `json:"s32_min"`
	S32Max          int32  `json:"s32_max"`
	PtrID           int    `json:"ptr_id,omitempty"`
	PtrOff          int64  `json:"ptr_off,omitempty"`     // exact constant offset (non-relational baseline)
	PtrVarOff       bool   `json:"ptr_var_off,omitempty"` // true if offset includes variable scalar
	PtrRange        int64  `json:"ptr_range,omitempty"`   // verified non-relational packet range
	MapSize         uint64 `json:"map_size,omitempty"`    // verified BPF map value size
	SpectreMasked   bool   `json:"spectre_masked,omitempty"`
	SpectreMaskBits uint   `json:"spectre_mask_bits,omitempty"`
	UntrustedInput  bool   `json:"untrusted_input,omitempty"`
}

func NewUninitReg() RegState5D {
	return RegState5D{Tag: TagUninit}
}

func NewScalarTop() RegState5D {
	return RegState5D{
		Tag:    TagScalar,
		Tnum:   Tnum64Top(),
		Umin:   0,
		Umax:   math.MaxUint64,
		Smin:   math.MinInt64,
		Smax:   math.MaxInt64,
		U32Min: 0,
		U32Max: math.MaxUint32,
		S32Min: math.MinInt32,
		S32Max: math.MaxInt32,
	}
}

func NewScalarConst(x uint64) RegState5D {
	lo := uint32(x)
	return RegState5D{
		Tag:    TagScalar,
		Tnum:   Tnum64Const(x),
		Umin:   x,
		Umax:   x,
		Smin:   int64(x),
		Smax:   int64(x),
		U32Min: lo,
		U32Max: lo,
		S32Min: int32(lo),
		S32Max: int32(lo),
	}
}

func NewScalarU64Range(lo, hi uint64) RegState5D {
	st := NewScalarTop()
	st.Umin = lo
	st.Umax = hi
	st.Tnum = Tnum64FromRange(lo, hi)
	if lo <= math.MaxInt64 && hi <= math.MaxInt64 {
		st.Smin = int64(lo)
		st.Smax = int64(hi)
	} else if lo > math.MaxInt64 && hi > math.MaxInt64 {
		st.Smin = int64(lo)
		st.Smax = int64(hi)
	}
	if (lo >> 32) == (hi >> 32) {
		st.U32Min = uint32(lo)
		st.U32Max = uint32(hi)
		if st.U32Min <= math.MaxInt32 && st.U32Max <= math.MaxInt32 {
			st.S32Min = int32(st.U32Min)
			st.S32Max = int32(st.U32Max)
		} else if st.U32Min > math.MaxInt32 && st.U32Max > math.MaxInt32 {
			st.S32Min = int32(st.U32Min)
			st.S32Max = int32(st.U32Max)
		}
	}
	return st
}

func NewPtrReg(tag RegTag, ptrID int, mapSize uint64) RegState5D {
	st := NewScalarTop()
	st.Tag = tag
	st.PtrID = ptrID
	st.MapSize = mapSize
	return st
}

type u64Piece struct{ lo, hi uint64 }
type u32Piece struct{ lo, hi uint32 }

func splitIntersectU64(umin, umax uint64, smin, smax int64) ([2]u64Piece, int) {
	var out [2]u64Piece
	if umin > umax || smin > smax {
		return out, 0
	}
	n := 0
	push := func(plo, phi uint64) {
		lo := max(umin, plo)
		hi := min(umax, phi)
		if lo <= hi {
			out[n] = u64Piece{lo, hi}
			n++
		}
	}
	if smin < 0 && smax >= 0 {
		push(0, uint64(smax))
		push(uint64(smin), math.MaxUint64)
	} else {
		push(uint64(smin), uint64(smax))
	}
	return out, n
}

func splitIntersectU32(u32Min, u32Max uint32, s32Min, s32Max int32) ([2]u32Piece, int) {
	var out [2]u32Piece
	if u32Min > u32Max || s32Min > s32Max {
		return out, 0
	}
	n := 0
	push := func(plo, phi uint32) {
		lo := max(u32Min, plo)
		hi := min(u32Max, phi)
		if lo <= hi {
			out[n] = u32Piece{lo, hi}
			n++
		}
	}
	if s32Min < 0 && s32Max >= 0 {
		push(0, uint32(s32Max))
		push(uint32(s32Min), math.MaxUint32)
	} else {
		push(uint32(s32Min), uint32(s32Max))
	}
	return out, n
}

// Reg5DNonEmptyWithWitness implements BPFCert.T2.reg5DNonEmpty_iff constructively.
func Reg5DNonEmptyWithWitness(st RegState5D) (uint64, bool) {
	if !st.Tnum.WellFormed() {
		return 0, false
	}
	// O(1) exact witness fast-path: st.Tnum.Val is always in gamma(st.Tnum).
	// If it already lies inside all 4 interval domains, it is immediately a valid witness;
	// if st.Tnum.Mask == 0 it is the unique element of gamma(st.Tnum), so failure proves emptiness.
	v := st.Tnum.Val
	sv := int64(v)
	lo := uint32(v)
	slo := int32(lo)
	if v >= st.Umin && v <= st.Umax &&
		sv >= st.Smin && sv <= st.Smax &&
		lo >= st.U32Min && lo <= st.U32Max &&
		slo >= st.S32Min && slo <= st.S32Max {
		return v, true
	}
	if st.Tnum.Mask == 0 {
		return 0, false
	}
	u64Boxes, n64 := splitIntersectU64(st.Umin, st.Umax, st.Smin, st.Smax)
	if n64 == 0 {
		return 0, false
	}
	u32Boxes, n32 := splitIntersectU32(st.U32Min, st.U32Max, st.S32Min, st.S32Max)
	if n32 == 0 {
		return 0, false
	}
	for i := 0; i < n64; i++ {
		for j := 0; j < n32; j++ {
			if w, ok := Box64_32Witness(
				st.Tnum.Val, st.Tnum.Mask,
				u64Boxes[i].lo, u64Boxes[i].hi,
				u32Boxes[j].lo, u32Boxes[j].hi,
			); ok {
				return w, true
			}
		}
	}
	return 0, false
}

func Reg5DNonEmpty(st RegState5D) bool {
	_, ok := Reg5DNonEmptyWithWitness(st)
	return ok
}

// NaiveNonEmpty models Linux's pre-arXiv:2611.23584 pairwise bounds check (misses
// parity/bitmask contradictions and 64/32 wrap-gap joint emptiness).
func NaiveNonEmpty(st RegState5D) bool {
	if !st.Tnum.WellFormed() {
		return false
	}
	if st.Umin > st.Umax || st.Smin > st.Smax || st.U32Min > st.U32Max || st.S32Min > st.S32Max {
		return false
	}
	if st.Umin > st.Tnum.Max() || st.Tnum.Min() > st.Umax {
		return false
	}
	if st.U32Min > st.Tnum.Subreg32().Max() || st.Tnum.Subreg32().Min() > st.U32Max {
		return false
	}
	return true
}

// HasWrapGapEmpty reports whether a state passes naive 64-bit tnum_step + pairwise checks
// yet is jointly empty ONLY because of the 64/32 wrap-gap detected by our 3-slab theorem.
func HasWrapGapEmpty(st RegState5D) bool {
	if !NaiveNonEmpty(st) {
		return false
	}
	if !TnumNonEmpty64(st.Tnum.Val, st.Tnum.Mask, st.Umin, st.Umax) {
		return false
	}
	if !TnumNonEmpty32(uint32(st.Tnum.Val), uint32(st.Tnum.Mask), st.U32Min, st.U32Max) {
		return false
	}
	return !Reg5DNonEmpty(st)
}

// Proj64To32Guarded applies the CVE-2020-8835 cured hi32-equality guarded projection.
// Returns true iff the hi32 guard fired and tightened [u32Min, u32Max].
func Proj64To32Guarded(st *RegState5D) bool {
	if st.Umin > st.Umax {
		return false
	}
	if (st.Umin >> 32) == (st.Umax >> 32) {
		lo32 := uint32(st.Umin)
		hi32 := uint32(st.Umax)
		if lo32 > st.U32Min {
			st.U32Min = lo32
		}
		if hi32 < st.U32Max {
			st.U32Max = hi32
		}
		return true
	}
	return false
}

// BoundsSync synchronizes the 5 abstract domains with CVE-2023-2163 & CVE-2020-8835 cures.
// Returns (syncedState, nonempty, hi32Projected).
func BoundsSync(st RegState5D, useExact3Slab bool) (RegState5D, bool, bool) {
	if st.Tag != TagScalar {
		return st, true, false
	}
	if useExact3Slab {
		if !Reg5DNonEmpty(st) {
			return st, false, false
		}
	} else {
		if !NaiveNonEmpty(st) {
			return st, false, false
		}
	}

	// Tighten [umin, umax] with tnum min/max (safe from inversion when guarded by Reg5DNonEmpty!).
	if st.Tnum.Min() > st.Umin {
		st.Umin = st.Tnum.Min()
	}
	if st.Tnum.Max() < st.Umax {
		st.Umax = st.Tnum.Max()
	}
	sub := st.Tnum.Subreg32()
	if sub.Min() > st.U32Min {
		st.U32Min = sub.Min()
	}
	if sub.Max() < st.U32Max {
		st.U32Max = sub.Max()
	}

	// Refine tnum from unsigned 64-bit interval via meet.
	if st.Umin <= st.Umax {
		if met, ok := st.Tnum.Meet(Tnum64FromRange(st.Umin, st.Umax)); ok {
			st.Tnum = met
		} else if useExact3Slab {
			return st, false, false
		}
	}

	// Tighten s64 <-> u64 when unsigned interval does not cross 2^63.
	if st.Umin <= math.MaxInt64 && st.Umax <= math.MaxInt64 {
		if int64(st.Umin) > st.Smin {
			st.Smin = int64(st.Umin)
		}
		if int64(st.Umax) < st.Smax {
			st.Smax = int64(st.Umax)
		}
	} else if st.Umin > math.MaxInt64 && st.Umax > math.MaxInt64 {
		if int64(st.Umin) > st.Smin {
			st.Smin = int64(st.Umin)
		}
		if int64(st.Umax) < st.Smax {
			st.Smax = int64(st.Umax)
		}
	}
	if st.Smin >= 0 && st.Smin <= st.Smax {
		if uint64(st.Smin) > st.Umin {
			st.Umin = uint64(st.Smin)
		}
		if uint64(st.Smax) < st.Umax {
			st.Umax = uint64(st.Smax)
		}
	} else if st.Smax < 0 && st.Smin <= st.Smax {
		if uint64(st.Smin) > st.Umin {
			st.Umin = uint64(st.Smin)
		}
		if uint64(st.Smax) < st.Umax {
			st.Umax = uint64(st.Smax)
		}
	}

	// CVE-2020-8835 cured hi32-equality guarded 64->32 projection.
	hi32Fired := Proj64To32Guarded(&st)

	// Tighten s32 <-> u32 when unsigned 32-bit interval does not cross 2^31.
	if st.U32Min <= math.MaxInt32 && st.U32Max <= math.MaxInt32 {
		if int32(st.U32Min) > st.S32Min {
			st.S32Min = int32(st.U32Min)
		}
		if int32(st.U32Max) < st.S32Max {
			st.S32Max = int32(st.U32Max)
		}
	} else if st.U32Min > math.MaxInt32 && st.U32Max > math.MaxInt32 {
		if int32(st.U32Min) > st.S32Min {
			st.S32Min = int32(st.U32Min)
		}
		if int32(st.U32Max) < st.S32Max {
			st.S32Max = int32(st.U32Max)
		}
	}
	if st.S32Min >= 0 && st.S32Min <= st.S32Max {
		if uint32(st.S32Min) > st.U32Min {
			st.U32Min = uint32(st.S32Min)
		}
		if uint32(st.S32Max) < st.U32Max {
			st.U32Max = uint32(st.S32Max)
		}
	} else if st.S32Max < 0 && st.S32Min <= st.S32Max {
		if uint32(st.S32Min) > st.U32Min {
			st.U32Min = uint32(st.S32Min)
		}
		if uint32(st.S32Max) < st.U32Max {
			st.U32Max = uint32(st.S32Max)
		}
	}

	// Final emptiness check catches all residual contradictions (parity, wrap-gap, sign split).
	if useExact3Slab {
		if !Reg5DNonEmpty(st) {
			return st, false, hi32Fired
		}
		// Tighten umin to exact tnum_step64(umin) when feasible (arXiv:2611.23584 precision gain!).
		oldUmin := st.Umin
		oldU32Min := st.U32Min
		if stepped, ok := TnumStep64(st.Tnum.Val, st.Tnum.Mask, st.Umin); ok && stepped <= st.Umax {
			st.Umin = stepped
		}
		if stepped32, ok := TnumStep32(uint32(st.Tnum.Val), uint32(st.Tnum.Mask), st.U32Min); ok && stepped32 <= st.U32Max {
			st.U32Min = stepped32
		}
		if st.Umin == oldUmin && st.U32Min == oldU32Min {
			return st, true, hi32Fired
		}
		return st, Reg5DNonEmpty(st), hi32Fired
	}
	return st, NaiveNonEmpty(st), hi32Fired
}

// =============================================================================
// 3. Certified ALU64 / ALU32 Scalar Transfers
// =============================================================================

func ScalarAdd64(a, b RegState5D, useExact3Slab bool) RegState5D {
	res := NewScalarTop()
	res.Tnum = TnumAdd64(a.Tnum, b.Tnum)
	res.UntrustedInput = a.UntrustedInput || b.UntrustedInput
	// Unsigned addition overflow check
	if a.Umax <= math.MaxUint64-b.Umax {
		res.Umin = a.Umin + b.Umin
		res.Umax = a.Umax + b.Umax
	}
	// Signed addition overflow check
	if !addInt64Overflows(a.Smin, b.Smin) && !addInt64Overflows(a.Smax, b.Smax) {
		res.Smin = a.Smin + b.Smin
		res.Smax = a.Smax + b.Smax
	}
	// 32-bit subregister addition
	if uint64(a.U32Max)+uint64(b.U32Max) <= math.MaxUint32 {
		res.U32Min = a.U32Min + b.U32Min
		res.U32Max = a.U32Max + b.U32Max
	}
	synced, _, _ := BoundsSync(res, useExact3Slab)
	return synced
}

func ScalarSub64(a, b RegState5D, useExact3Slab bool) RegState5D {
	res := NewScalarTop()
	res.Tnum = TnumSub64(a.Tnum, b.Tnum)
	res.UntrustedInput = a.UntrustedInput || b.UntrustedInput
	if a.Umin >= b.Umax {
		res.Umin = a.Umin - b.Umax
		res.Umax = a.Umax - b.Umin
	}
	if !subInt64Overflows(a.Smin, b.Smax) && !subInt64Overflows(a.Smax, b.Smin) {
		res.Smin = a.Smin - b.Smax
		res.Smax = a.Smax - b.Smin
	}
	synced, _, _ := BoundsSync(res, useExact3Slab)
	return synced
}

func ScalarMul64(a, b RegState5D, useExact3Slab bool) RegState5D {
	res := NewScalarTop()
	res.UntrustedInput = a.UntrustedInput || b.UntrustedInput
	if a.Tnum.IsConst() && b.Tnum.IsConst() {
		return NewScalarConst(a.Tnum.Val * b.Tnum.Val)
	}
	hi, lo := bits.Mul64(a.Umax, b.Umax)
	if hi == 0 {
		_, loMin := bits.Mul64(a.Umin, b.Umin)
		res.Umin = loMin
		res.Umax = lo
		res.Tnum = Tnum64FromRange(res.Umin, res.Umax)
	}
	synced, _, _ := BoundsSync(res, useExact3Slab)
	return synced
}

func ScalarDiv64(a, b RegState5D, useExact3Slab bool) RegState5D {
	// Caller MUST verify b.Umin >= 1 before invoking ScalarDiv64.
	res := NewScalarTop()
	res.UntrustedInput = a.UntrustedInput || b.UntrustedInput
	if b.Umin >= 1 {
		res.Umin = a.Umin / b.Umax
		res.Umax = a.Umax / b.Umin
		res.Tnum = Tnum64FromRange(res.Umin, res.Umax)
	}
	synced, _, _ := BoundsSync(res, useExact3Slab)
	return synced
}

func ScalarMod64(a, b RegState5D, useExact3Slab bool) RegState5D {
	res := NewScalarTop()
	res.UntrustedInput = a.UntrustedInput || b.UntrustedInput
	if b.Umin >= 1 {
		res.Umin = 0
		res.Umax = min(a.Umax, b.Umax-1)
		res.Tnum = Tnum64FromRange(res.Umin, res.Umax)
	}
	synced, _, _ := BoundsSync(res, useExact3Slab)
	return synced
}

func ScalarAnd64(a, b RegState5D, useExact3Slab bool) RegState5D {
	res := NewScalarTop()
	res.Tnum = TnumAnd64(a.Tnum, b.Tnum)
	res.Umin = res.Tnum.Min()
	res.Umax = min(res.Tnum.Max(), min(a.Umax, b.Umax))
	// Recognize Spectre-v1 power-of-2 index masking: x & (2^k - 1).
	if b.Tnum.IsConst() {
		if k, ok := pow2MaskBits(b.Tnum.Val); ok {
			res.SpectreMasked = true
			res.SpectreMaskBits = k
		}
	} else if a.Tnum.IsConst() {
		if k, ok := pow2MaskBits(a.Tnum.Val); ok {
			res.SpectreMasked = true
			res.SpectreMaskBits = k
		}
	}
	res.UntrustedInput = (a.UntrustedInput || b.UntrustedInput) && !res.SpectreMasked
	synced, _, _ := BoundsSync(res, useExact3Slab)
	synced.SpectreMasked = res.SpectreMasked
	synced.SpectreMaskBits = res.SpectreMaskBits
	synced.UntrustedInput = res.UntrustedInput
	return synced
}

func ScalarOr64(a, b RegState5D, useExact3Slab bool) RegState5D {
	res := NewScalarTop()
	res.Tnum = TnumOr64(a.Tnum, b.Tnum)
	res.Umin = max(res.Tnum.Min(), max(a.Umin, b.Umin))
	res.Umax = res.Tnum.Max()
	res.UntrustedInput = a.UntrustedInput || b.UntrustedInput
	synced, _, _ := BoundsSync(res, useExact3Slab)
	return synced
}

func ScalarXor64(a, b RegState5D, useExact3Slab bool) RegState5D {
	res := NewScalarTop()
	res.Tnum = TnumXor64(a.Tnum, b.Tnum)
	res.Umin = res.Tnum.Min()
	res.Umax = res.Tnum.Max()
	res.UntrustedInput = a.UntrustedInput || b.UntrustedInput
	synced, _, _ := BoundsSync(res, useExact3Slab)
	return synced
}

func ScalarLsh64(a RegState5D, shift uint, useExact3Slab bool) RegState5D {
	res := NewScalarTop()
	res.Tnum = TnumLsh64(a.Tnum, shift)
	res.Umin = res.Tnum.Min()
	res.Umax = res.Tnum.Max()
	if shift < 64 && a.Umax <= (math.MaxUint64>>shift) {
		res.Umin = max(res.Umin, a.Umin<<shift)
		res.Umax = min(res.Umax, a.Umax<<shift)
	}
	res.UntrustedInput = a.UntrustedInput
	synced, _, _ := BoundsSync(res, useExact3Slab)
	return synced
}

func ScalarRsh64(a RegState5D, shift uint, useExact3Slab bool) RegState5D {
	res := NewScalarTop()
	res.Tnum = TnumRsh64(a.Tnum, shift)
	if shift < 64 {
		res.Umin = max(res.Tnum.Min(), a.Umin>>shift)
		res.Umax = min(res.Tnum.Max(), a.Umax>>shift)
	}
	res.UntrustedInput = a.UntrustedInput
	synced, _, _ := BoundsSync(res, useExact3Slab)
	return synced
}

func ScalarArsh64(a RegState5D, shift uint, useExact3Slab bool) RegState5D {
	res := NewScalarTop()
	res.Tnum = TnumArsh64(a.Tnum, shift)
	if shift < 64 {
		res.Smin = a.Smin >> shift
		res.Smax = a.Smax >> shift
	}
	res.UntrustedInput = a.UntrustedInput
	synced, _, _ := BoundsSync(res, useExact3Slab)
	return synced
}

// ZeroExtend32 implements eBPF ALU32 zero-extension of upper 32 bits (CVE-2021-3490 & CVE-2021-31440 cured).
func ZeroExtend32(t32 Tnum32, u32Min, u32Max uint32, useExact3Slab bool) RegState5D {
	res := NewScalarTop()
	res.Tnum = t32.ZeroExtend64()
	lo := max(u32Min, t32.Min())
	hi := min(u32Max, t32.Max())
	res.U32Min = lo
	res.U32Max = hi
	res.Umin = uint64(lo)
	res.Umax = uint64(hi)
	res.Smin = int64(lo)
	res.Smax = int64(hi)
	synced, _, _ := BoundsSync(res, useExact3Slab)
	return synced
}

func ScalarAdd32(a, b RegState5D, useExact3Slab bool) RegState5D {
	t32 := TnumAdd32(a.Tnum.Subreg32(), b.Tnum.Subreg32())
	var lo, hi uint32 = t32.Min(), t32.Max()
	if uint64(a.U32Max)+uint64(b.U32Max) <= math.MaxUint32 {
		lo = max(lo, a.U32Min+b.U32Min)
		hi = min(hi, a.U32Max+b.U32Max)
	}
	res := ZeroExtend32(t32, lo, hi, useExact3Slab)
	res.UntrustedInput = a.UntrustedInput || b.UntrustedInput
	return res
}

func ScalarSub32(a, b RegState5D, useExact3Slab bool) RegState5D {
	t32 := TnumSub32(a.Tnum.Subreg32(), b.Tnum.Subreg32())
	var lo, hi uint32 = t32.Min(), t32.Max()
	if a.U32Min >= b.U32Max {
		lo = max(lo, a.U32Min-b.U32Max)
		hi = min(hi, a.U32Max-b.U32Min)
	}
	res := ZeroExtend32(t32, lo, hi, useExact3Slab)
	res.UntrustedInput = a.UntrustedInput || b.UntrustedInput
	return res
}

func ScalarAnd32(a, b RegState5D, useExact3Slab bool) RegState5D {
	t32 := TnumAnd32(a.Tnum.Subreg32(), b.Tnum.Subreg32())
	lo := t32.Min()
	hi := min(t32.Max(), min(a.U32Max, b.U32Max))
	res := ZeroExtend32(t32, lo, hi, useExact3Slab)
	if b.Tnum.Subreg32().Mask == 0 {
		if k, ok := pow2MaskBits(uint64(b.Tnum.Subreg32().Val)); ok {
			res.SpectreMasked = true
			res.SpectreMaskBits = k
		}
	} else if a.Tnum.Subreg32().Mask == 0 {
		if k, ok := pow2MaskBits(uint64(a.Tnum.Subreg32().Val)); ok {
			res.SpectreMasked = true
			res.SpectreMaskBits = k
		}
	}
	res.UntrustedInput = (a.UntrustedInput || b.UntrustedInput) && !res.SpectreMasked
	return res
}

func ScalarOr32(a, b RegState5D, useExact3Slab bool) RegState5D {
	t32 := TnumOr32(a.Tnum.Subreg32(), b.Tnum.Subreg32())
	lo := max(t32.Min(), max(a.U32Min, b.U32Min))
	hi := t32.Max()
	res := ZeroExtend32(t32, lo, hi, useExact3Slab)
	res.UntrustedInput = a.UntrustedInput || b.UntrustedInput
	return res
}

func ScalarXor32(a, b RegState5D, useExact3Slab bool) RegState5D {
	t32 := TnumXor32(a.Tnum.Subreg32(), b.Tnum.Subreg32())
	res := ZeroExtend32(t32, t32.Min(), t32.Max(), useExact3Slab)
	res.UntrustedInput = a.UntrustedInput || b.UntrustedInput
	return res
}

func ScalarLsh32(a RegState5D, shift uint, useExact3Slab bool) RegState5D {
	t32 := TnumLsh32(a.Tnum.Subreg32(), shift)
	lo, hi := t32.Min(), t32.Max()
	if shift < 32 && uint64(a.U32Max) <= (uint64(math.MaxUint32)>>shift) {
		lo = max(lo, a.U32Min<<shift)
		hi = min(hi, a.U32Max<<shift)
	}
	res := ZeroExtend32(t32, lo, hi, useExact3Slab)
	res.UntrustedInput = a.UntrustedInput
	return res
}

func ScalarRsh32(a RegState5D, shift uint, useExact3Slab bool) RegState5D {
	t32 := TnumRsh32(a.Tnum.Subreg32(), shift)
	lo, hi := t32.Min(), t32.Max()
	if shift < 32 {
		lo = max(lo, a.U32Min>>shift)
		hi = min(hi, a.U32Max>>shift)
	}
	res := ZeroExtend32(t32, lo, hi, useExact3Slab)
	res.UntrustedInput = a.UntrustedInput
	return res
}

func ScalarMov32(a RegState5D, useExact3Slab bool) RegState5D {
	t32 := a.Tnum.Subreg32()
	res := ZeroExtend32(t32, a.U32Min, a.U32Max, useExact3Slab)
	res.SpectreMasked = a.SpectreMasked && a.SpectreMaskBits <= 32
	res.SpectreMaskBits = a.SpectreMaskBits
	res.UntrustedInput = a.UntrustedInput
	return res
}

// JoinState computes the sound join of two 5-domain register states (used for state merging).
func JoinState(a, b RegState5D) RegState5D {
	if a.Tag != b.Tag {
		return NewUninitReg()
	}
	if a.Tag != TagScalar {
		if a.PtrID == b.PtrID && a.PtrOff == b.PtrOff && !a.PtrVarOff && !b.PtrVarOff {
			res := a
			res.PtrRange = min(a.PtrRange, b.PtrRange)
			res.MapSize = min(a.MapSize, b.MapSize)
			return res
		}
		return NewUninitReg()
	}
	res := RegState5D{
		Tag:            TagScalar,
		Tnum:           a.Tnum.Join(b.Tnum),
		Umin:           min(a.Umin, b.Umin),
		Umax:           max(a.Umax, b.Umax),
		Smin:           min(a.Smin, b.Smin),
		Smax:           max(a.Smax, b.Smax),
		U32Min:         min(a.U32Min, b.U32Min),
		U32Max:         max(a.U32Max, b.U32Max),
		S32Min:         min(a.S32Min, b.S32Min),
		S32Max:         max(a.S32Max, b.S32Max),
		SpectreMasked:  a.SpectreMasked && b.SpectreMasked,
		UntrustedInput: a.UntrustedInput || b.UntrustedInput,
	}
	if res.SpectreMasked {
		res.SpectreMaskBits = max(a.SpectreMaskBits, b.SpectreMaskBits)
	}
	return res
}

func pow2MaskBits(v uint64) (uint, bool) {
	if v == 0 {
		return 0, false
	}
	// v == 2^k - 1 <=> (v & (v + 1)) == 0
	if (v & (v + 1)) == 0 {
		return uint(bits.OnesCount64(v)), true
	}
	return 0, false
}

func addInt64Overflows(a, b int64) bool {
	if b > 0 && a > math.MaxInt64-b {
		return true
	}
	if b < 0 && a < math.MinInt64-b {
		return true
	}
	return false
}

func subInt64Overflows(a, b int64) bool {
	if b < 0 && a > math.MaxInt64+b {
		return true
	}
	if b > 0 && a < math.MinInt64+b {
		return true
	}
	return false
}
