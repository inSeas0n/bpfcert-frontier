package domain

import (
	"math"
	"math/rand/v2"
	"sync"
	"testing"
)

func TestTnumStep32And64RandomizedSoundAndMinimal(t *testing.T) {
	rng := rand.New(rand.NewPCG(20261215, 42))

	// 1. Exhaustive 8-bit check via TnumStep32 (exact soundness + minimality)
	for v := uint32(0); v < 64; v++ {
		for m := uint32(0); m < 64; m++ {
			if (v & m) != 0 {
				if _, ok := TnumStep32(v, m, 0); ok {
					t.Fatalf("ill-formed tnum (%d,%d) should fail", v, m)
				}
				continue
			}
			for lo := uint32(0); lo < 70; lo++ {
				y, ok := TnumStep32(v, m, lo)
				// Brute-force oracle
				wantOk := false
				var wantY uint32
				for x := lo; x <= (v | m); x++ {
					if (x &^ m) == v {
						wantOk = true
						wantY = x
						break
					}
				}
				if ok != wantOk || (ok && y != wantY) {
					t.Fatalf("TnumStep32(%#x,%#x,%#x) = (%#x,%v), want (%#x,%v)",
						v, m, lo, y, ok, wantY, wantOk)
				}
			}
		}
	}

	// 2. Randomized 64-bit soundness & witness check across 20,000 samples
	for i := 0; i < 20000; i++ {
		m := rng.Uint64()
		v := rng.Uint64() &^ m
		lo := rng.Uint64()
		y, ok := TnumStep64(v, m, lo)
		if lo > (v | m) {
			if ok {
				t.Fatalf("expected ok=false when lo=%#x > max=%#x", lo, v|m)
			}
			continue
		}
		if !ok {
			t.Fatalf("expected ok=true for v=%#x m=%#x lo=%#x", v, m, lo)
		}
		if y < lo || (y&^m) != v {
			t.Fatalf("unsound TnumStep64(%#x,%#x,%#x) = %#x", v, m, lo, y)
		}
		// Spot-check minimality: if y > lo, y-1 cannot match tnum unless y-1 < lo
		if y > lo && ((y-1)&^m) == v {
			t.Fatalf("non-minimal TnumStep64(%#x,%#x,%#x) = %#x (y-1 also matches)", v, m, lo, y)
		}
	}
}

func TestThreeSlabWrapGapAndWitness(t *testing.T) {
	// Z3-2 / T2 wrap-gap witness: u64 in [5, 2^32 + 2] and u32 in [3, 4] -> empty!
	st := NewScalarTop()
	st.Umin = 5
	st.Umax = (uint64(1) << 32) + 2
	st.U32Min = 3
	st.U32Max = 4
	if !NaiveNonEmpty(st) {
		t.Fatal("wrap-gap state must pass naive pairwise check")
	}
	if Reg5DNonEmpty(st) {
		t.Fatal("wrap-gap state must be detected empty by 3-slab 5-domain check")
	}
	if !HasWrapGapEmpty(st) {
		t.Fatal("HasWrapGapEmpty should be true")
	}

	// Neighboring state [5, 2^32 + 3] and u32 in [3, 4] has concrete witness 2^32 + 3!
	st.Umax = (uint64(1) << 32) + 3
	w, ok := Reg5DNonEmptyWithWitness(st)
	if !ok || w != (uint64(1)<<32)+3 {
		t.Fatalf("expected witness 2^32+3, got (%#x, %v)", w, ok)
	}

	// Z3-5 arXiv:2611.23584 dead-path witness
	z5 := NewScalarTop()
	z5.Tnum = Tnum64{Val: 17179869185, Mask: 13835058072462032894}
	z5.Umin = 4611686035607257087
	z5.Umax = 4611686035607257088
	if !NaiveNonEmpty(z5) {
		t.Fatal("Z3-5 witness should pass NaiveNonEmpty")
	}
	if Reg5DNonEmpty(z5) {
		t.Fatal("Z3-5 witness must be caught empty by Reg5DNonEmpty")
	}
}

func TestReg5DConcurrentRaceSafety(t *testing.T) {
	const workers = 8
	const perWorker = 2000
	var wg sync.WaitGroup
	wg.Add(workers)
	for w := 0; w < workers; w++ {
		go func(seed uint64) {
			defer wg.Done()
			rng := rand.New(rand.NewPCG(seed, 999))
			for i := 0; i < perWorker; i++ {
				m := rng.Uint64()
				v := rng.Uint64() &^ m
				a64 := rng.Uint64()
				b64 := a64 + (rng.Uint64() & 0x1_0000_00FF)
				if b64 < a64 {
					b64 = math.MaxUint64
				}
				lo32 := rng.Uint32()
				hi32 := lo32 + (rng.Uint32() & 0xFF)
				if hi32 < lo32 {
					hi32 = math.MaxUint32
				}
				st := NewScalarTop()
				st.Tnum = Tnum64{Val: v, Mask: m}
				st.Umin = a64
				st.Umax = b64
				st.U32Min = lo32
				st.U32Max = hi32
				if x, ok := Reg5DNonEmptyWithWitness(st); ok {
					if !st.Tnum.Contains(x) || x < st.Umin || x > st.Umax ||
						uint32(x) < st.U32Min || uint32(x) > st.U32Max {
						t.Errorf("invalid witness x=%#x for state %+v", x, st)
						return
					}
				}
			}
		}(uint64(w + 1))
	}
	wg.Wait()
}

func TestCVEGatesInDomain(t *testing.T) {
	// CVE-2020-8835: hi32 mismatch refuses projection
	st := NewScalarU64Range(0, (uint64(1)<<32)+1)
	if Proj64To32Guarded(&st) {
		t.Fatal("Proj64To32Guarded must refuse cross-hi32 projection")
	}
	if st.U32Max != math.MaxUint32 {
		t.Fatalf("expected u32Max unchanged, got %d", st.U32Max)
	}

	// Same hi32 projects soundly
	st2 := NewScalarU64Range((uint64(1)<<32)+10, (uint64(1)<<32)+200)
	if !Proj64To32Guarded(&st2) || st2.U32Min != 10 || st2.U32Max != 200 {
		t.Fatalf("same-hi32 projection failed: %+v", st2)
	}

	// TnumAdd64 carry soundness
	a := Tnum64{Val: 0, Mask: 1}
	b := Tnum64{Val: 1, Mask: 0}
	s := TnumAdd64(a, b)
	if !s.WellFormed() || !s.Contains(1) || !s.Contains(2) {
		t.Fatalf("TnumAdd64 carry unsound: %+v", s)
	}
}
