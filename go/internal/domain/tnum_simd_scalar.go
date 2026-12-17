//go:build !amd64 || !goexperiment.simd

// Package domain: portable scalar fallback for bulk Tnum64 register-file join/meet.
// SPDX-License-Identifier: MIT
package domain

// TnumSIMDActive reports whether AVX-512 simd/archsimd bulk Tnum64 kernels are active.
func TnumSIMDActive() bool {
	return false
}

func joinTnum64RegFileImpl(a, b *Tnum64RegFile) Tnum64RegFile {
	return joinTnum64RegFileScalar(a, b)
}

func meetTnum64RegFileImpl(a, b *Tnum64RegFile) (Tnum64RegFile, uint16) {
	return meetTnum64RegFileScalar(a, b)
}
