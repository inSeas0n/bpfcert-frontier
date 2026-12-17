package eqsat

import (
	"reflect"
	"sync"
	"testing"
)

func assertNoScanType(t *testing.T, rt reflect.Type) {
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

func TestEqSatNoScanStructuralAssertions(t *testing.T) {
	assertNoScanType(t, reflect.TypeOf(Node{}))
	assertNoScanType(t, reflect.TypeOf(stepNode{}))
	assertNoScanType(t, reflect.TypeOf(pktBoundEntry{}))
	assertNoScanType(t, reflect.TypeOf(DerivationStep{}))
}

func TestRelEGraphOverflowRootsAndChainOrder(t *testing.T) {
	g := NewRelEGraph()
	g.BindFreshRoot(10, false, true) // r10 = data_end

	// Create 6 distinct packet roots to exercise both inline [4]pktBoundEntry and overflow map.
	for i := 0; i < 6; i++ {
		reg := i
		g.BindFreshRoot(reg, true, false)
		g.AssignAlias(9, reg) // keep r9 as offset-0 base for final root
		g.AddConstOffset(10*i+1, reg, 14, true)
		g.AddConstOffset(10*i+2, reg, int64(8+i), true)
		prom, bound, wf := g.RecordPacketUpperBound(reg, 10)
		want := int64(22 + i)
		if !prom || bound != want || wf {
			t.Fatalf("root %d: got (%v, %d, %v), want (true, %d, false)", i, prom, bound, wf, want)
		}
	}

	c := g.Clone()
	// Mutate clone root 5 and confirm original is unaffected.
	c.AddConstOffset(99, 5, 10, true)
	prom, bound, wf := c.RecordPacketUpperBound(5, 10)
	if !prom || bound != 37 || wf {
		t.Fatalf("clone root 5 promotion failed: (%v, %d, %v)", prom, bound, wf)
	}

	origProof := g.CheckPacketAccess(9, 0, 27)
	if !origProof.Safe || origProof.RootVerifiedMax != 27 {
		t.Fatalf("original graph mutated by clone: %+v", origProof)
	}
	if len(origProof.Chain) != 2 ||
		origProof.Chain[0] != (DerivationStep{PC: 51, Delta: 14}) ||
		origProof.Chain[1] != (DerivationStep{PC: 52, Delta: 13}) {
		t.Fatalf("unexpected original derivation chain: %+v", origProof.Chain)
	}

	cloneProof := c.CheckPacketAccess(9, 0, 37)
	if !cloneProof.Safe || cloneProof.RootVerifiedMax != 37 || len(cloneProof.Chain) != 3 {
		t.Fatalf("unexpected clone proof: %+v", cloneProof)
	}
	if cloneProof.Chain[2] != (DerivationStep{PC: 99, Delta: 10}) {
		t.Fatalf("unexpected clone derivation tail: %+v", cloneProof.Chain)
	}
}

func TestRelEGraphConcurrentCloneRaceSafety(t *testing.T) {
	base := NewRelEGraph()
	base.BindFreshRoot(2, true, false)
	base.BindFreshRoot(3, false, true)
	base.AssignAlias(4, 2)
	base.AddConstOffset(1, 4, 14, true)
	base.RecordPacketUpperBound(4, 3)

	var wg sync.WaitGroup
	for w := 0; w < 8; w++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			for i := 0; i < 200; i++ {
				snap := base.Clone()
				snap.AssignAlias(5, 4)
				snap.AddConstOffset(id*1000+i, 5, int64(4+(i%16)), true)
				prom, bound, wf := snap.RecordPacketUpperBound(5, 3)
				want := int64(14 + 4 + (i % 16))
				if !prom || bound != want || wf {
					t.Errorf("worker %d iter %d: got (%v, %d, %v), want %d", id, i, prom, bound, wf, want)
					return
				}
				p := snap.CheckPacketAccess(4, 0, 4)
				if !p.Safe || p.RootVerifiedMax != want {
					t.Errorf("worker %d iter %d: bad proof %+v", id, i, p)
					return
				}
			}
		}(w)
	}
	wg.Wait()

	// Base must remain completely untouched at bound=14.
	pBase := base.CheckPacketAccess(2, 0, 14)
	if !pBase.Safe || pBase.RootVerifiedMax != 14 {
		t.Fatalf("base graph corrupted: %+v", pBase)
	}
}

func FuzzRelEGraphCloneIsolation(f *testing.F) {
	f.Add([]byte{1, 14, 2, 20, 3, 4, 4, 8, 5, 16})
	f.Add([]byte{0, 255, 7, 1, 2, 100, 6, 3})

	f.Fuzz(func(t *testing.T, ops []byte) {
		g := NewRelEGraph()
		g.BindFreshRoot(2, true, false)
		g.BindFreshRoot(3, false, true)
		g.AssignAlias(4, 2)

		for i := 0; i+1 < len(ops); i += 2 {
			op := ops[i] % 6
			arg := ops[i+1]
			reg := 4 + int(arg%6)
			switch op {
			case 0:
				g.AssignAlias(reg, 2+int(arg%5))
			case 1:
				g.AddConstOffset(i, reg, int64(arg%64), true)
			case 2:
				g.AddUnknownOffset(reg)
			case 3:
				g.RecordPacketUpperBound(reg, 3)
			case 4:
				snap := g.Clone()
				before := g.CheckPacketAccess(2, 0, 1)
				snap.AddConstOffset(i+1000, reg, int64(arg%32)+1, true)
				snap.RecordPacketUpperBound(reg, 3)
				after := g.CheckPacketAccess(2, 0, 1)
				if before.Safe != after.Safe || before.RootVerifiedMax != after.RootVerifiedMax {
					t.Fatalf("clone leaked mutation to parent: before=%+v after=%+v", before, after)
				}
			case 5:
				p := g.CheckPacketAccess(reg, 0, 1)
				if p.Safe {
					if p.NoWrapFailed || p.RootVerifiedMax > MaxSafePacketOffset {
						t.Fatalf("Wall H3 invariant violated: %+v", p)
					}
					var sum int64
					for _, st := range p.Chain {
						sum += st.Delta
					}
					if sum != p.RootVerifiedMax {
						t.Fatalf("derivation chain sum %d != verifiedMax %d", sum, p.RootVerifiedMax)
					}
				}
			}
		}
	})
}

func BenchmarkRelEGraphCloneHeavy(b *testing.B) {
	g := NewRelEGraph()
	g.BindFreshRoot(2, true, false)
	g.BindFreshRoot(3, false, true)
	g.AssignAlias(4, 2)
	for hop := 0; hop < 12; hop++ {
		g.AddConstOffset(hop+1, 4, 8, true)
		if hop == 3 {
			g.AssignAlias(5, 4)
		}
		if hop == 7 {
			g.AssignAlias(6, 4)
		}
	}
	g.RecordPacketUpperBound(4, 3)

	b.ReportAllocs()
	b.ResetTimer()
	var sink int64
	for b.Loop() {
		c := g.Clone()
		p := c.CheckPacketAccess(5, 16, 4)
		sink += p.RootVerifiedMax
	}
	if sink == 0 {
		b.Fatal("unexpected zero sink")
	}
}
