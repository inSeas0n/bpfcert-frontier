package leanemit

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"bpfcert/internal/ebpf"
)

func runLeanZeroAxiomCheck(t *testing.T, name, leanSrc string) {
	t.Helper()
	dir := t.TempDir()
	path := filepath.Join(dir, SanitizeIdent(name)+".lean")
	if err := os.WriteFile(path, []byte(leanSrc), 0o644); err != nil {
		t.Fatalf("write lean cert: %v", err)
	}
	cmd := exec.Command("lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", path)
	cmd.Env = append(os.Environ(), "CUDA_VISIBLE_DEVICES=-1")
	outBytes, err := cmd.CombinedOutput()
	out := string(outBytes)
	if err != nil {
		t.Fatalf("lean failed on %s: %v\nOutput:\n%s\nSource:\n%s", name, err, out, leanSrc)
	}
	if !strings.Contains(out, "does not depend on any axioms") {
		t.Fatalf("emitted cert for %s is NOT literally zero-axiom!\nOutput:\n%s", name, out)
	}
	if strings.Contains(out, "depends on axioms:") {
		t.Fatalf("emitted cert for %s leaked axioms!\nOutput:\n%s", name, out)
	}
}

func TestEmittedSafeAndCounterexampleCertsAreLiterallyZeroAxiom(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("lean not on PATH")
	}

	// 1. SAFE XDP + EqSat-AI + Spectre-v1 + wrap-gap dead-path + div + shift cert
	progSafe := &ebpf.Program{
		Name:               "xdp_full_feature_cert",
		ExpectedSafe:       true,
		MapValueSize:       256,
		RequireSpectreMask: true,
		Instructions: []ebpf.Instruction{
			{Op: ebpf.OpLdxMem, Dst: 6, Src: 1, Off: 0, Size: 4}, // r6 = data
			{Op: ebpf.OpLdxMem, Dst: 7, Src: 1, Off: 4, Size: 4}, // r7 = data_end
			{Op: ebpf.OpMov64Reg, Dst: 2, Src: 6},
			{Op: ebpf.OpAdd64Imm, Dst: 2, Imm: 14},
			{Op: ebpf.OpJgtReg, Dst: 2, Src: 7, Off: 16}, // if r2 > data_end goto drop
			{Op: ebpf.OpMov64Reg, Dst: 3, Src: 2},        // alias
			{Op: ebpf.OpAdd64Imm, Dst: 2, Imm: 20},
			{Op: ebpf.OpJgtReg, Dst: 2, Src: 7, Off: 13},          // if r2 > data_end goto drop
			{Op: ebpf.OpLdxMem, Dst: 4, Src: 3, Off: 16, Size: 4}, // EqSat-AI load [30, 34)
			{Op: ebpf.OpOr64Imm, Dst: 4, Imm: 1},                  // non-zero divisor
			{Op: ebpf.OpMov64Imm, Dst: 5, Imm: 100},
			{Op: ebpf.OpDiv64Reg, Dst: 5, Src: 4},            // div check
			{Op: ebpf.OpRsh32Imm, Dst: 5, Imm: 2},            // shift32 check
			{Op: ebpf.OpCall, Imm: ebpf.HelperMapLookupElem}, // r0 = map_val_or_null
			{Op: ebpf.OpJeqImm, Dst: 0, Imm: 0, Off: 6},      // NULL guard
			{Op: ebpf.OpAnd64Imm, Dst: 4, Imm: 0xFF},         // Spectre-v1 2^8 mask (u64 <= 255)
			{Op: ebpf.OpAnd64Imm, Dst: 4, Imm: 0x7F},         // <= 127 so +1 fits in 256
			{Op: ebpf.OpAdd64Reg, Dst: 0, Src: 4},
			{Op: ebpf.OpLdxMem, Dst: 0, Src: 0, Off: 0, Size: 1},
			{Op: ebpf.OpMov64Imm, Dst: 0, Imm: 2},
			{Op: ebpf.OpExit},
			{Op: ebpf.OpMov64Imm, Dst: 0, Imm: 1},
			{Op: ebpf.OpExit},
		},
	}
	resSafe := ebpf.Verify(progSafe, ebpf.ModeFull)
	if resSafe.Verdict != ebpf.VerdictSafe {
		t.Fatalf("expected SAFE, got %+v", resSafe)
	}
	runLeanZeroAxiomCheck(t, progSafe.Name, EmitCertificate(resSafe))

	// 2. SAFE wrap-gap dead-path pruning cert
	progWG := &ebpf.Program{
		Name:         "dead_path_wrap_gap_cert",
		ExpectedSafe: true,
		Instructions: []ebpf.Instruction{
			{Op: ebpf.OpCall, Imm: ebpf.HelperKtimeGetNs},
			{Op: ebpf.OpJltImm, Dst: 0, Imm: 5, Off: 5},
			{Op: ebpf.OpJgtImm, Dst: 0, Imm: (1 << 32) + 2, Off: 4},
			{Op: ebpf.OpJlt32Imm, Dst: 0, Imm: 3, Off: 3},
			{Op: ebpf.OpJgt32Imm, Dst: 0, Imm: 4, Off: 2},
			{Op: ebpf.OpMov64Imm, Dst: 0, Imm: 9}, // dead!
			{Op: ebpf.OpExit},
			{Op: ebpf.OpMov64Imm, Dst: 0, Imm: 2},
			{Op: ebpf.OpExit},
		},
	}
	resWG := ebpf.Verify(progWG, ebpf.ModeFull)
	if resWG.Verdict != ebpf.VerdictSafe || resWG.WrapGapsPruned < 1 {
		t.Fatalf("expected wrap-gap pruned SAFE, got %+v", resWG)
	}
	runLeanZeroAxiomCheck(t, progWG.Name, EmitCertificate(resWG))

	// 3. UNSAFE OOB + stack + wrap-around counterexample certs
	attacks := []*ebpf.Program{
		{
			Name: "atk_oob_15b",
			Instructions: []ebpf.Instruction{
				{Op: ebpf.OpLdxMem, Dst: 2, Src: 1, Off: 0, Size: 4},
				{Op: ebpf.OpLdxMem, Dst: 3, Src: 1, Off: 4, Size: 4},
				{Op: ebpf.OpMov64Reg, Dst: 4, Src: 2},
				{Op: ebpf.OpAdd64Imm, Dst: 4, Imm: 14},
				{Op: ebpf.OpJgtReg, Dst: 4, Src: 3, Off: 2},
				{Op: ebpf.OpLdxMem, Dst: 0, Src: 2, Off: 14, Size: 1},
				{Op: ebpf.OpExit},
				{Op: ebpf.OpMov64Imm, Dst: 0, Imm: 1},
				{Op: ebpf.OpExit},
			},
		},
		{
			Name: "atk_stack_oob",
			Instructions: []ebpf.Instruction{
				{Op: ebpf.OpMov64Imm, Dst: 0, Imm: 1},
				{Op: ebpf.OpStxMem, Dst: 10, Src: 0, Off: -520, Size: 8},
				{Op: ebpf.OpExit},
			},
		},
		{
			Name: "atk_ptr_or_null",
			Instructions: []ebpf.Instruction{
				{Op: ebpf.OpCall, Imm: ebpf.HelperMapLookupElem},
				{Op: ebpf.OpAdd64Imm, Dst: 0, Imm: 8},
				{Op: ebpf.OpExit},
			},
		},
	}
	for _, atk := range attacks {
		resAtk := ebpf.Verify(atk, ebpf.ModeFull)
		if resAtk.Verdict == ebpf.VerdictSafe {
			t.Fatalf("attack %s unexpectedly verified SAFE", atk.Name)
		}
		runLeanZeroAxiomCheck(t, atk.Name, EmitCertificate(resAtk))
	}
}
