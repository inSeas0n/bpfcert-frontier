package domain

import (
	"encoding/binary"
	"math/rand/v2"
	"reflect"
	"testing"
)

func assertDomainNoScanType(t *testing.T, rt reflect.Type) {
	t.Helper()
	var walk func(typ reflect.Type, path string)
	walk = func(typ reflect.Type, path string) {
		switch typ.Kind() {
		case reflect.Pointer, reflect.UnsafePointer, reflect.Slice, reflect.Map,
			reflect.Chan, reflect.Func, reflect.Interface, reflect.String:
			t.Fatalf("noscan violation: %s has pointer-bearing kind %s (%s)", path, typ.Kind(), typ)
		case reflect.Struct:
			for i := 0; i < typ.NumField(); i++ {
				f := typ.Field(i)
				walk(f.Type, path+"."+f.Name)
			}
		case reflect.Array:
			walk(typ.Elem(), path+"[]")
		}
	}
	walk(rt, rt.Name())
}

func TestDomainNoScanStructuralAssertions(t *testing.T) {
	assertDomainNoScanType(t, reflect.TypeOf(Tnum64{}))
	assertDomainNoScanType(t, reflect.TypeOf(Tnum32{}))
	assertDomainNoScanType(t, reflect.TypeOf(Tnum64RegFile{}))
	assertDomainNoScanType(t, reflect.TypeOf(RegState5D{}))
}

func TestTnum64RegFileSIMDVsScalarParity(t *testing.T) {
	rng := rand.New(rand.NewPCG(20261217, 127))

	for iter := 0; iter < 10000; iter++ {
		var a, b Tnum64RegFile
		for i := 0; i < NumBPFRegs; i++ {
			ma := rng.Uint64()
			va := rng.Uint64() &^ ma
			mb := rng.Uint64()
			vb := rng.Uint64() &^ mb
			// Periodically inject ill-formed tnums (v & m != 0) and exact matches.
			if iter%17 == 0 && i == iter%NumBPFRegs {
				va |= 1
				ma |= 1
			}
			if iter%23 == 0 && i == (iter+3)%NumBPFRegs {
				vb |= 0x8000_0000_0000_0000
				mb |= 0x8000_0000_0000_0000
			}
			if iter%5 == 0 {
				// Encourage compatible meets
				common := rng.Uint64()
				va = common &^ ma
				vb = common &^ mb
			}
			a.Val[i], a.Mask[i] = va, ma
			b.Val[i], b.Mask[i] = vb, mb
		}
		// Dirty padding lanes 11..15 in inputs to verify output padding is always zeroed.
		for i := NumBPFRegs; i < 16; i++ {
			a.Val[i] = ^uint64(0)
			a.Mask[i] = ^uint64(0)
			b.Val[i] = 0xDEADBEEF
			b.Mask[i] = 0xCAFEBABE
		}

		gotJoin := a.Join(&b)
		refJoin := joinTnum64RegFileScalar(&a, &b)
		if gotJoin != refJoin {
			t.Fatalf("iter %d: Join mismatch\ngot=%+v\nref=%+v", iter, gotJoin, refJoin)
		}
		for i := 0; i < NumBPFRegs; i++ {
			want := Tnum64{Val: a.Val[i], Mask: a.Mask[i]}.Join(Tnum64{Val: b.Val[i], Mask: b.Mask[i]})
			if gotJoin.Val[i] != want.Val || gotJoin.Mask[i] != want.Mask {
				t.Fatalf("iter %d lane %d: Join=(%#x,%#x), want (%#x,%#x)",
					iter, i, gotJoin.Val[i], gotJoin.Mask[i], want.Val, want.Mask)
			}
		}

		gotMeet, gotMask := a.Meet(&b)
		refMeet, refMask := meetTnum64RegFileScalar(&a, &b)
		if gotMeet != refMeet || gotMask != refMask {
			t.Fatalf("iter %d: Meet mismatch\ngot=(%+v, %#03x)\nref=(%+v, %#03x)",
				iter, gotMeet, gotMask, refMeet, refMask)
		}
		for i := 0; i < NumBPFRegs; i++ {
			want, wantOk := Tnum64{Val: a.Val[i], Mask: a.Mask[i]}.Meet(Tnum64{Val: b.Val[i], Mask: b.Mask[i]})
			gotOk := (gotMask & (uint16(1) << uint(i))) != 0
			if gotOk != wantOk || gotMeet.Val[i] != want.Val || gotMeet.Mask[i] != want.Mask {
				t.Fatalf("iter %d lane %d: Meet=(%#x,%#x,%v), want (%#x,%#x,%v)",
					iter, i, gotMeet.Val[i], gotMeet.Mask[i], gotOk, want.Val, want.Mask, wantOk)
			}
		}
		for i := NumBPFRegs; i < 16; i++ {
			if gotJoin.Val[i] != 0 || gotJoin.Mask[i] != 0 || gotMeet.Val[i] != 0 || gotMeet.Mask[i] != 0 {
				t.Fatalf("iter %d padding lane %d non-zero", iter, i)
			}
		}
	}

	// Verify JoinStates11 matches per-register JoinState bit-for-bit.
	var ra, rb [NumBPFRegs]RegState5D
	for i := 0; i < NumBPFRegs; i++ {
		if i%3 == 0 {
			ra[i] = NewPtrReg(TagPtrPacket, 100, 0)
			ra[i].PtrRange = int64(20 + i)
			rb[i] = NewPtrReg(TagPtrPacket, 100, 0)
			rb[i].PtrRange = int64(14 + i)
		} else {
			ra[i] = NewScalarU64Range(uint64(i*10), uint64(i*10+50))
			rb[i] = NewScalarU64Range(uint64(i*10+5), uint64(i*10+90))
		}
	}
	gotBulk := JoinStates11(&ra, &rb)
	for i := 0; i < NumBPFRegs; i++ {
		want := JoinState(ra[i], rb[i])
		if gotBulk[i] != want {
			t.Fatalf("JoinStates11 lane %d = %+v, want %+v", i, gotBulk[i], want)
		}
	}
}

func FuzzTnum64RegFileParity(f *testing.F) {
	seed := make([]byte, NumBPFRegs*4*8)
	for i := range seed {
		seed[i] = byte(i * 31)
	}
	f.Add(seed)

	f.Fuzz(func(t *testing.T, data []byte) {
		var a, b Tnum64RegFile
		off := 0
		readU64 := func() uint64 {
			if off+8 > len(data) {
				return 0
			}
			v := binary.LittleEndian.Uint64(data[off : off+8])
			off += 8
			return v
		}
		for i := 0; i < NumBPFRegs; i++ {
			a.Val[i] = readU64()
			a.Mask[i] = readU64()
			b.Val[i] = readU64()
			b.Mask[i] = readU64()
		}
		gotJ := a.Join(&b)
		refJ := joinTnum64RegFileScalar(&a, &b)
		if gotJ != refJ {
			t.Fatalf("Join parity mismatch")
		}
		gotM, gotMask := a.Meet(&b)
		refM, refMask := meetTnum64RegFileScalar(&a, &b)
		if gotM != refM || gotMask != refMask {
			t.Fatalf("Meet parity mismatch: %#x vs %#x", gotMask, refMask)
		}
	})
}

func BenchmarkTnum64RegFileJoin(b *testing.B) {
	rng := rand.New(rand.NewPCG(1, 2))
	var fa, fb Tnum64RegFile
	for i := 0; i < NumBPFRegs; i++ {
		ma := rng.Uint64()
		mb := rng.Uint64()
		fa.Val[i], fa.Mask[i] = rng.Uint64()&^ma, ma
		fb.Val[i], fb.Mask[i] = rng.Uint64()&^mb, mb
	}
	b.ReportAllocs()
	b.ResetTimer()
	var sink uint64
	for b.Loop() {
		out := fa.Join(&fb)
		sink ^= out.Val[0] ^ out.Mask[10]
	}
	if sink == 0x123456789ABCDEF0 {
		b.Fatal("unreachable")
	}
}

func BenchmarkTnum64RegFileMeet(b *testing.B) {
	rng := rand.New(rand.NewPCG(3, 4))
	var fa, fb Tnum64RegFile
	for i := 0; i < NumBPFRegs; i++ {
		common := rng.Uint64()
		ma := rng.Uint64()
		mb := rng.Uint64()
		fa.Val[i], fa.Mask[i] = common&^ma, ma
		fb.Val[i], fb.Mask[i] = common&^mb, mb
	}
	b.ReportAllocs()
	b.ResetTimer()
	var sink uint64
	for b.Loop() {
		out, mask := fa.Meet(&fb)
		sink ^= out.Val[0] ^ uint64(mask)
	}
	if sink == 0x123456789ABCDEF0 {
		b.Fatal("unreachable")
	}
}
