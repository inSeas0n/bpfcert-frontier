package ebpf

import (
	"reflect"
	"testing"
)

// buildBranchHeavyXDPProgram constructs a Cilium/Katran-style multi-header XDP parser
// with chained EqSat-AI packet pointer aliases and diamond feature branches to stress
// flow-sensitive branch cloning, dead-path pruning, and packet access certification.
func buildBranchHeavyXDPProgram(numDiamonds int) *Program {
	ins := []Instruction{
		{Op: OpLdxMem, Dst: 2, Src: 1, Off: 0, Size: 4},  // 0: r2 = data
		{Op: OpLdxMem, Dst: 3, Src: 1, Off: 4, Size: 4},  // 1: r3 = data_end
		{Op: OpMov64Reg, Dst: 4, Src: 2},                 // 2: r4 = data
		{Op: OpAdd64Imm, Dst: 4, Imm: 14},                // 3: r4 = data + 14 (eth)
		{Op: OpJgtReg, Dst: 4, Src: 3, Off: 0},           // 4: patched to drop
		{Op: OpMov64Reg, Dst: 5, Src: 4},                 // 5: r5 = ip_hdr alias (off 14)
		{Op: OpAdd64Imm, Dst: 4, Imm: 20},                // 6: r4 += 20 (off 34)
		{Op: OpJgtReg, Dst: 4, Src: 3, Off: 0},           // 7: patched to drop
		{Op: OpMov64Reg, Dst: 6, Src: 4},                 // 8: r6 = l4_hdr alias (off 34)
		{Op: OpAdd64Imm, Dst: 4, Imm: 20},                // 9: r4 += 20 (off 54)
		{Op: OpJgtReg, Dst: 4, Src: 3, Off: 0},           // 10: patched to drop
		{Op: OpLdxMem, Dst: 7, Src: 5, Off: 12, Size: 4}, // 11: EqSat load [26, 30)
		{Op: OpLdxMem, Dst: 8, Src: 6, Off: 0, Size: 4},  // 12: EqSat load [34, 38)
		{Op: OpMov64Imm, Dst: 9, Imm: 0},                 // 13: accumulator r9 = 0
	}
	dropPatchPCs := []int{4, 7, 10}

	// Each diamond splits on an independent packet-loaded flag bit (1 << d), performs
	// an aliased packet load + ALU update on each arm, and rejoins at the next diamond.
	for d := 0; d < numDiamonds; d++ {
		bitMask := int64(1) << uint(d)
		pktOff := int64((d * 2) % 16)
		// if (r7 & bitMask) != 0 goto armB (+4 -> skip 4 instructions of armA)
		ins = append(ins,
			Instruction{Op: OpJsetImm, Dst: 7, Imm: bitMask, Off: 4},
			// armA:
			Instruction{Op: OpLdxMem, Dst: 0, Src: 5, Off: pktOff, Size: 2},
			Instruction{Op: OpAdd64Reg, Dst: 9, Src: 0},
			Instruction{Op: OpXor64Imm, Dst: 8, Imm: int64(d + 1)},
			Instruction{Op: OpJa, Off: 3}, // jump over armB
			// armB:
			Instruction{Op: OpLdxMem, Dst: 0, Src: 6, Off: pktOff, Size: 2},
			Instruction{Op: OpAdd64Reg, Dst: 9, Src: 0},
			Instruction{Op: OpOr64Imm, Dst: 8, Imm: 1},
		)
	}

	// Epilogue: pass + drop
	ins = append(ins,
		Instruction{Op: OpLdxMem, Dst: 0, Src: 5, Off: 16, Size: 4}, // final EqSat load [30, 34)
		Instruction{Op: OpMov64Imm, Dst: 0, Imm: 2},                 // XDP_PASS
		Instruction{Op: OpExit},
	)
	dropPC := len(ins)
	ins = append(ins,
		Instruction{Op: OpMov64Imm, Dst: 0, Imm: 1}, // XDP_DROP
		Instruction{Op: OpExit},
	)
	for _, pc := range dropPatchPCs {
		ins[pc].Off = int64(dropPC - (pc + 1))
	}

	return &Program{
		Name:         "xdp_branch_heavy_diamonds",
		ExpectedSafe: true,
		Instructions: ins,
	}
}

func TestBranchHeavyXDPVerificationAndDeterminism(t *testing.T) {
	prog := buildBranchHeavyXDPProgram(8)
	r1 := Verify(prog, ModeFull)
	r2 := Verify(prog, ModeFull)
	if r1.Verdict != VerdictSafe {
		t.Fatalf("expected SAFE on branch-heavy XDP program, got %+v", r1)
	}
	if r1.EqSatProvedAccesses < 100 || r1.StatesExplored < 1000 {
		t.Fatalf("expected deep EqSat branch exploration, got states=%d eqsat=%d",
			r1.StatesExplored, r1.EqSatProvedAccesses)
	}
	if !reflect.DeepEqual(r1, r2) {
		t.Fatalf("non-deterministic VerifyResult across runs")
	}
}

func BenchmarkVerifyBranchHeavyXDPFull(b *testing.B) {
	prog := buildBranchHeavyXDPProgram(8)
	b.ReportAllocs()
	b.ResetTimer()
	var sink int
	for b.Loop() {
		res := Verify(prog, ModeFull)
		if res.Verdict != VerdictSafe {
			b.Fatalf("unexpected verdict: %s", res.Verdict)
		}
		sink += res.StatesExplored
	}
	if sink == 0 {
		b.Fatal("unexpected zero sink")
	}
}

func BenchmarkVerifyCiliumAliasedFull(b *testing.B) {
	prog := sampleCiliumAliasedProgram()
	b.ReportAllocs()
	b.ResetTimer()
	var sink int
	for b.Loop() {
		res := Verify(prog, ModeFull)
		if res.Verdict != VerdictSafe {
			b.Fatalf("unexpected verdict: %s", res.Verdict)
		}
		sink += res.StatesExplored
	}
	if sink == 0 {
		b.Fatal("unexpected zero sink")
	}
}
