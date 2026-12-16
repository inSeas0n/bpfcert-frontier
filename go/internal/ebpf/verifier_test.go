package ebpf

import (
	"sync"
	"testing"
)

func sampleCiliumAliasedProgram() *Program {
	return &Program{
		Name:         "cilium_aliased_cursor",
		ExpectedSafe: true,
		Instructions: []Instruction{
			{Op: OpLdxMem, Dst: 2, Src: 1, Off: 0, Size: 4},  // r2 = data
			{Op: OpLdxMem, Dst: 3, Src: 1, Off: 4, Size: 4},  // r3 = data_end
			{Op: OpMov64Reg, Dst: 4, Src: 2},                 // r4 = data
			{Op: OpAdd64Imm, Dst: 4, Imm: 14},                // r4 = data + 14
			{Op: OpJgtReg, Dst: 4, Src: 3, Off: 6},           // if r4 > data_end goto drop
			{Op: OpMov64Reg, Dst: 5, Src: 4},                 // r5 = ip_hdr alias (off 14)
			{Op: OpAdd64Imm, Dst: 4, Imm: 20},                // r4 += 20 (off 34)
			{Op: OpJgtReg, Dst: 4, Src: 3, Off: 3},           // if r4 > data_end goto drop
			{Op: OpLdxMem, Dst: 0, Src: 5, Off: 16, Size: 4}, // load [r5 + 16, 4] = [30, 34)
			{Op: OpMov64Imm, Dst: 0, Imm: 2},                 // XDP_PASS
			{Op: OpExit},
			{Op: OpMov64Imm, Dst: 0, Imm: 1}, // drop: XDP_DROP
			{Op: OpExit},
		},
	}
}

func sampleDeadPathWrapGapProgram() *Program {
	// Constructs u64 in [5, 2^32 + 2] and u32 in [3, 4], with an OOB inside the unreachable dead branch!
	return &Program{
		Name:         "dead_path_wrap_gap",
		ExpectedSafe: true,
		Instructions: []Instruction{
			{Op: OpLdxMem, Dst: 6, Src: 1, Off: 0, Size: 4},    // r6 = data
			{Op: OpCall, Imm: HelperKtimeGetNs},                // r0 = 64-bit scalar
			{Op: OpJltImm, Dst: 0, Imm: 5, Off: 6},             // if r0 < 5 goto safe_exit
			{Op: OpJgtImm, Dst: 0, Imm: (1 << 32) + 2, Off: 5}, // if r0 > 2^32+2 goto safe_exit
			{Op: OpJlt32Imm, Dst: 0, Imm: 3, Off: 4},           // if u32(r0) < 3 goto safe_exit
			{Op: OpJgt32Imm, Dst: 0, Imm: 4, Off: 3},           // if u32(r0) > 4 goto safe_exit
			// UNREACHABLE 64/32 wrap-gap dead path!
			{Op: OpLdxMem, Dst: 7, Src: 6, Off: 100, Size: 4}, // unguarded load (dead!)
			{Op: OpMov64Imm, Dst: 0, Imm: 1},
			{Op: OpExit},
			// safe_exit:
			{Op: OpMov64Imm, Dst: 0, Imm: 2},
			{Op: OpExit},
		},
	}
}

func TestModesBaselineVsTnumStepVsFull(t *testing.T) {
	cilium := sampleCiliumAliasedProgram()
	baseRes := Verify(cilium, ModeBaseline)
	fullRes := Verify(cilium, ModeFull)
	if baseRes.Verdict == VerdictSafe {
		t.Fatalf("expected non-relational baseline false rejection on aliased cursor, got SAFE")
	}
	if fullRes.Verdict != VerdictSafe || fullRes.EqSatProvedAccesses < 1 {
		t.Fatalf("expected EqSat-AI ModeFull SAFE with >=1 EqSat-proved access, got %+v", fullRes)
	}

	wrapGap := sampleDeadPathWrapGapProgram()
	wgBase := Verify(wrapGap, ModeBaseline)
	wgFull := Verify(wrapGap, ModeFull)
	if wgBase.Verdict == VerdictSafe {
		t.Fatalf("baseline without 3-slab should enter wrap-gap dead branch and fail, got SAFE")
	}
	if wgFull.Verdict != VerdictSafe || wgFull.WrapGapsPruned < 1 {
		t.Fatalf("ModeFull must prune 64/32 wrap-gap dead path and verify SAFE, got %+v", wgFull)
	}
}

func TestFailClosedAndAttacks(t *testing.T) {
	// Unknown opcode -> UNSUPPORTED_FAIL_CLOSED
	pBadOp := &Program{
		Name: "bad_op",
		Instructions: []Instruction{
			{Op: OpCode("BOGUS_OP_FE"), Dst: 0},
			{Op: OpExit},
		},
	}
	r := Verify(pBadOp, ModeFull)
	if r.Verdict != VerdictUnsupportedFailClosed || r.Category != "UNSUPPORTED_OPCODE" {
		t.Fatalf("expected UNSUPPORTED_FAIL_CLOSED, got %+v", r)
	}

	// Unknown helper -> UNSUPPORTED_FAIL_CLOSED
	pBadHelper := &Program{
		Name: "bad_helper",
		Instructions: []Instruction{
			{Op: OpCall, Imm: 9999},
			{Op: OpExit},
		},
	}
	r2 := Verify(pBadHelper, ModeFull)
	if r2.Verdict != VerdictUnsupportedFailClosed || r2.Category != "UNSUPPORTED_HELPER" {
		t.Fatalf("expected UNSUPPORTED_HELPER fail-closed, got %+v", r2)
	}

	// Back-edge loop -> BACK_EDGE_LOOP
	pLoop := &Program{
		Name: "back_edge",
		Instructions: []Instruction{
			{Op: OpMov64Imm, Dst: 0, Imm: 0},
			{Op: OpJa, Off: -2},
		},
	}
	r3 := Verify(pLoop, ModeFull)
	if r3.Verdict != VerdictUnsafe || r3.Category != "BACK_EDGE_LOOP" {
		t.Fatalf("expected BACK_EDGE_LOOP rejection, got %+v", r3)
	}

	// Concurrent verification race test
	var wg sync.WaitGroup
	for i := 0; i < 8; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for j := 0; j < 20; j++ {
				if Verify(sampleCiliumAliasedProgram(), ModeFull).Verdict != VerdictSafe {
					t.Errorf("concurrent verify failed")
				}
				if Verify(sampleDeadPathWrapGapProgram(), ModeFull).Verdict != VerdictSafe {
					t.Errorf("concurrent wrap-gap verify failed")
				}
			}
		}()
	}
	wg.Wait()
}
