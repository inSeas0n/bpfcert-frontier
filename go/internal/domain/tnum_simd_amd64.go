//go:build amd64 && goexperiment.simd

// Package domain: opt-in AVX-512 simd/archsimd 512-bit bulk Tnum64 register-file
// lattice join/meet (Wall 1: CGO_ENABLED=0, Go stdlib only).
// SPDX-License-Identifier: MIT
package domain

import "simd/archsimd"

var hasAVX512 = archsimd.X86.AVX512()

// TnumSIMDActive reports whether AVX-512 simd/archsimd bulk Tnum64 kernels are active.
func TnumSIMDActive() bool {
	return hasAVX512
}

func joinTnum64RegFileImpl(a, b *Tnum64RegFile) Tnum64RegFile {
	if !hasAVX512 {
		return joinTnum64RegFileScalar(a, b)
	}
	var out Tnum64RegFile
	zero := archsimd.BroadcastUint64x8(0)
	allOnes := archsimd.BroadcastUint64x8(^uint64(0))

	// Chunk 0: lanes 0..7 (R0..R7)
	va0 := archsimd.LoadUint64x8(a.Val[:8])
	ma0 := archsimd.LoadUint64x8(a.Mask[:8])
	vb0 := archsimd.LoadUint64x8(b.Val[:8])
	mb0 := archsimd.LoadUint64x8(b.Mask[:8])

	bad0 := va0.And(ma0).Or(vb0.And(mb0)).NotEqual(zero)
	m0 := ma0.Or(mb0).Or(va0.Xor(vb0))
	v0 := va0.AndNot(m0)
	zero.IfElse(bad0, v0).Store(out.Val[:8])
	allOnes.IfElse(bad0, m0).Store(out.Mask[:8])

	// Chunk 1: lanes 8..15 (R8..R10 active; lanes 11..15 zeroed via mask 0x07)
	va1 := archsimd.LoadUint64x8(a.Val[8:16])
	ma1 := archsimd.LoadUint64x8(a.Mask[8:16])
	vb1 := archsimd.LoadUint64x8(b.Val[8:16])
	mb1 := archsimd.LoadUint64x8(b.Mask[8:16])

	bad1 := va1.And(ma1).Or(vb1.And(mb1)).NotEqual(zero)
	m1 := ma1.Or(mb1).Or(va1.Xor(vb1))
	v1 := va1.AndNot(m1)
	activeHi := archsimd.Mask64x8FromBits(0x07)
	zero.IfElse(bad1, v1).IfElse(activeHi, zero).Store(out.Val[8:16])
	allOnes.IfElse(bad1, m1).IfElse(activeHi, zero).Store(out.Mask[8:16])

	return out
}

func meetTnum64RegFileImpl(a, b *Tnum64RegFile) (Tnum64RegFile, uint16) {
	if !hasAVX512 {
		return meetTnum64RegFileScalar(a, b)
	}
	var out Tnum64RegFile
	zero := archsimd.BroadcastUint64x8(0)

	// Chunk 0: lanes 0..7 (R0..R7)
	va0 := archsimd.LoadUint64x8(a.Val[:8])
	ma0 := archsimd.LoadUint64x8(a.Mask[:8])
	vb0 := archsimd.LoadUint64x8(b.Val[:8])
	mb0 := archsimd.LoadUint64x8(b.Mask[:8])

	bad0 := va0.And(ma0).Or(vb0.And(mb0))
	conflict0 := va0.Xor(vb0).AndNot(ma0.Or(mb0))
	fail0 := bad0.Or(conflict0).NotEqual(zero)
	m0 := ma0.And(mb0)
	v0 := va0.Or(vb0).AndNot(m0)
	zero.IfElse(fail0, v0).Store(out.Val[:8])
	zero.IfElse(fail0, m0).Store(out.Mask[:8])
	validMask := uint16(^fail0.ToBits())

	// Chunk 1: lanes 8..10 active (mask 0x07); lanes 11..15 zeroed
	va1 := archsimd.LoadUint64x8(a.Val[8:16])
	ma1 := archsimd.LoadUint64x8(a.Mask[8:16])
	vb1 := archsimd.LoadUint64x8(b.Val[8:16])
	mb1 := archsimd.LoadUint64x8(b.Mask[8:16])

	bad1 := va1.And(ma1).Or(vb1.And(mb1))
	conflict1 := va1.Xor(vb1).AndNot(ma1.Or(mb1))
	fail1 := bad1.Or(conflict1).NotEqual(zero)
	m1 := ma1.And(mb1)
	v1 := va1.Or(vb1).AndNot(m1)
	activeHi := archsimd.Mask64x8FromBits(0x07)
	zero.IfElse(fail1, v1).IfElse(activeHi, zero).Store(out.Val[8:16])
	zero.IfElse(fail1, m1).IfElse(activeHi, zero).Store(out.Mask[8:16])
	validMask |= uint16((^fail1.ToBits())&0x07) << 8

	return out, validMask
}
