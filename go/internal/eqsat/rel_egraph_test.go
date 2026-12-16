package eqsat

import "testing"

func TestRelEGraphTransitiveXDPAndNoWrapGuard(t *testing.T) {
	g := NewRelEGraph()
	g.BindFreshRoot(2, true, false) // r2 = data
	g.BindFreshRoot(3, false, true) // r3 = data_end

	// r4 = r2 + 14; r5 = r4 (alias); r4 += 20; check r4 <= r3
	g.AssignAlias(4, 2)
	g.AddConstOffset(1, 4, 14, true)
	g.AssignAlias(5, 4)
	g.AddConstOffset(3, 4, 20, true)

	promoted, bound, wrapFail := g.RecordPacketUpperBound(4, 3)
	if !promoted || bound != 34 || wrapFail {
		t.Fatalf("expected promoted bound=34, got (%v, %d, %v)", promoted, bound, wrapFail)
	}

	// Alias r5 (offset 14) reading [16, 20) => root [30, 34) <= 34 SAFE
	pSafe := g.CheckPacketAccess(5, 16, 4)
	if !pSafe.Safe || pSafe.RootVerifiedMax != 34 || pSafe.RootAccessOff != 30 {
		t.Fatalf("expected safe aliased access, got %+v", pSafe)
	}

	// Off-by-one: r5 reading [17, 21) => root [31, 35) > 34 UNSAFE
	pOOB := g.CheckPacketAccess(5, 17, 4)
	if pOOB.Safe {
		t.Fatalf("expected off-by-one OOB rejection, got %+v", pOOB)
	}

	// Clone isolation & Wall H3 no_wrap guard
	gWrap := g.Clone()
	gWrap.AssignAlias(6, 2)
	gWrap.AddUnknownOffset(6) // unproved wrap-around
	prom2, _, wf2 := gWrap.RecordPacketUpperBound(6, 3)
	if prom2 || !wf2 {
		t.Fatalf("Wall H3 violated: unknown-offset pointer must fail no_wrap guard, got (%v, %v)", prom2, wf2)
	}
	pWrap := gWrap.CheckPacketAccess(6, 0, 4)
	if pWrap.Safe || !pWrap.NoWrapFailed {
		t.Fatalf("expected NoWrapFailed rejection, got %+v", pWrap)
	}
}
