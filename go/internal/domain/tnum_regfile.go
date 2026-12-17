// Package domain: Structure-of-Arrays (SoA) 11-register Tnum64 register file for
// bulk SIMD lattice join/meet with zero pointer fields (strictly noscan).
//
// Zero external dependencies (Go stdlib only).
// SPDX-License-Identifier: MIT
package domain

// NumBPFRegs is the architectural Linux eBPF register count (R0..R10).
const NumBPFRegs = 11

// AllBPFRegsMask is the 11-bit bitmask covering R0..R10.
const AllBPFRegsMask uint16 = (1 << NumBPFRegs) - 1

// Tnum64RegFile packs R0..R10 tristate bitvectors in a pointer-free (noscan)
// 16-lane Structure-of-Arrays layout aligned for 2x 512-bit AVX-512 Uint64x8 ops.
// Padding lanes 11..15 are kept zero.
type Tnum64RegFile struct {
	Val  [16]uint64
	Mask [16]uint64
}

// LoadTnum64RegFile extracts the 11 register Tnum64 values into a compact SoA file.
func LoadTnum64RegFile(regs *[NumBPFRegs]RegState5D) Tnum64RegFile {
	var rf Tnum64RegFile
	for i := 0; i < NumBPFRegs; i++ {
		rf.Val[i] = regs[i].Tnum.Val
		rf.Mask[i] = regs[i].Tnum.Mask
	}
	return rf
}

// StoreToRegs writes the 11 register Tnum64 values back into regs.
func (rf *Tnum64RegFile) StoreToRegs(regs *[NumBPFRegs]RegState5D) {
	for i := 0; i < NumBPFRegs; i++ {
		regs[i].Tnum = Tnum64{Val: rf.Val[i], Mask: rf.Mask[i]}
	}
}

// Join computes the lane-wise sound least upper bound across all 11 eBPF registers.
// Uses AVX-512 Uint64x8 when built with GOEXPERIMENT=simd on AVX-512 hardware,
// and an identical scalar fallback otherwise.
func (rf *Tnum64RegFile) Join(other *Tnum64RegFile) Tnum64RegFile {
	return joinTnum64RegFileImpl(rf, other)
}

// Meet computes the lane-wise exact lattice meet across all 11 eBPF registers.
// Bit i of validMask is 1 iff lane i is well-formed and non-empty; failed lanes
// are zeroed in the returned Tnum64RegFile.
func (rf *Tnum64RegFile) Meet(other *Tnum64RegFile) (Tnum64RegFile, uint16) {
	return meetTnum64RegFileImpl(rf, other)
}

// MeetAll computes the lane-wise meet and returns ok=true iff all 11 lanes succeeded.
func (rf *Tnum64RegFile) MeetAll(other *Tnum64RegFile) (Tnum64RegFile, bool) {
	out, mask := meetTnum64RegFileImpl(rf, other)
	return out, mask == AllBPFRegsMask
}

// JoinStates11 joins two full 11-register eBPF abstract register files,
// executing the 11-lane Tnum64 lattice join in bulk via Tnum64RegFile.Join.
func JoinStates11(a, b *[NumBPFRegs]RegState5D) [NumBPFRegs]RegState5D {
	rfA := LoadTnum64RegFile(a)
	rfB := LoadTnum64RegFile(b)
	joinedTnum := rfA.Join(&rfB)

	var out [NumBPFRegs]RegState5D
	for i := 0; i < NumBPFRegs; i++ {
		ra, rb := a[i], b[i]
		if ra.Tag != rb.Tag {
			out[i] = NewUninitReg()
			continue
		}
		if ra.Tag != TagScalar {
			if ra.PtrID == rb.PtrID && ra.PtrOff == rb.PtrOff && !ra.PtrVarOff && !rb.PtrVarOff {
				res := ra
				res.PtrRange = min(ra.PtrRange, rb.PtrRange)
				res.MapSize = min(ra.MapSize, rb.MapSize)
				out[i] = res
			} else {
				out[i] = NewUninitReg()
			}
			continue
		}
		res := RegState5D{
			Tag:            TagScalar,
			Tnum:           Tnum64{Val: joinedTnum.Val[i], Mask: joinedTnum.Mask[i]},
			Umin:           min(ra.Umin, rb.Umin),
			Umax:           max(ra.Umax, rb.Umax),
			Smin:           min(ra.Smin, rb.Smin),
			Smax:           max(ra.Smax, rb.Smax),
			U32Min:         min(ra.U32Min, rb.U32Min),
			U32Max:         max(ra.U32Max, rb.U32Max),
			S32Min:         min(ra.S32Min, rb.S32Min),
			S32Max:         max(ra.S32Max, rb.S32Max),
			SpectreMasked:  ra.SpectreMasked && rb.SpectreMasked,
			UntrustedInput: ra.UntrustedInput || rb.UntrustedInput,
		}
		if res.SpectreMasked {
			res.SpectreMaskBits = max(ra.SpectreMaskBits, rb.SpectreMaskBits)
		}
		out[i] = res
	}
	return out
}

func joinTnum64RegFileScalar(a, b *Tnum64RegFile) Tnum64RegFile {
	var out Tnum64RegFile
	for i := 0; i < NumBPFRegs; i++ {
		va, ma := a.Val[i], a.Mask[i]
		vb, mb := b.Val[i], b.Mask[i]
		if (va&ma) != 0 || (vb&mb) != 0 {
			out.Val[i] = 0
			out.Mask[i] = ^uint64(0)
			continue
		}
		m := ma | mb | (va ^ vb)
		out.Val[i] = va &^ m
		out.Mask[i] = m
	}
	return out
}

func meetTnum64RegFileScalar(a, b *Tnum64RegFile) (Tnum64RegFile, uint16) {
	var out Tnum64RegFile
	var validMask uint16
	for i := 0; i < NumBPFRegs; i++ {
		va, ma := a.Val[i], a.Mask[i]
		vb, mb := b.Val[i], b.Mask[i]
		if (va&ma) != 0 || (vb&mb) != 0 {
			continue
		}
		if ((va ^ vb) &^ (ma | mb)) != 0 {
			continue
		}
		m := ma & mb
		out.Val[i] = (va | vb) &^ m
		out.Mask[i] = m
		validMask |= uint16(1) << uint(i)
	}
	return out, validMask
}
