// Command bpfcert is BPFCert's zero-dep (CGO_ENABLED=0) Linux eBPF verifier,
// cross-engine bit-exact parity oracle, microbenchmark driver, and standalone
// zero-axiom Pure-Init Lean 4.37.0 certificate emitter.
//
// SPDX-License-Identifier: MIT
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"time"

	"bpfcert/internal/domain"
	"bpfcert/internal/ebpf"
	"bpfcert/internal/leanemit"
)

func main() {
	if len(os.Args) < 2 {
		usage()
		os.Exit(2)
	}
	switch os.Args[1] {
	case "verify":
		cmdVerify(os.Args[2:])
	case "batch-verify":
		cmdBatchVerify(os.Args[2:])
	case "parity-check":
		cmdParityCheck(os.Args[2:])
	case "bench":
		cmdBench(os.Args[2:])
	case "audit-cves":
		cmdAuditCVEs(os.Args[2:])
	default:
		fmt.Fprintf(os.Stderr, "unknown subcommand %q\n", os.Args[1])
		usage()
		os.Exit(2)
	}
}

func usage() {
	fmt.Fprintln(os.Stderr, "usage: bpfcert <verify|batch-verify|parity-check|bench|audit-cves> [flags]")
}

func cmdVerify(args []string) {
	fs := flag.NewFlagSet("verify", flag.ExitOnError)
	input := fs.String("input", "", "path to eBPF program JSON")
	modeStr := fs.String("mode", "full", "verification mode: full|tnum_step|baseline")
	emitLean := fs.String("emit-lean", "", "optional path to write standalone Lean 4.37.0 cert")
	_ = fs.Parse(args)

	if *input == "" {
		fmt.Fprintln(os.Stderr, "--input is required")
		os.Exit(2)
	}
	raw, err := os.ReadFile(*input)
	if err != nil {
		fmt.Fprintf(os.Stderr, "read input: %v\n", err)
		os.Exit(1)
	}
	var prog ebpf.Program
	if err := json.Unmarshal(raw, &prog); err != nil {
		fmt.Fprintf(os.Stderr, "decode program json: %v\n", err)
		os.Exit(1)
	}

	mode := parseMode(*modeStr)
	t0 := time.Now()
	res := ebpf.Verify(&prog, mode)
	elapsedUs := float64(time.Since(t0).Nanoseconds()) / 1000.0

	if *emitLean != "" {
		leanSrc := leanemit.EmitCertificate(res)
		if err := os.MkdirAll(filepath.Dir(*emitLean), 0o755); err != nil {
			fmt.Fprintf(os.Stderr, "mkdir lean dir: %v\n", err)
			os.Exit(1)
		}
		if err := os.WriteFile(*emitLean, []byte(leanSrc), 0o644); err != nil {
			fmt.Fprintf(os.Stderr, "write lean cert: %v\n", err)
			os.Exit(1)
		}
	}

	out := struct {
		ebpf.VerifyResult
		VerifyLatencyUs float64 `json:"verify_latency_us"`
	}{
		VerifyResult:    res,
		VerifyLatencyUs: elapsedUs,
	}
	enc := json.NewEncoder(os.Stdout)
	enc.SetIndent("", "  ")
	_ = enc.Encode(out)
}

func cmdBatchVerify(args []string) {
	fs := flag.NewFlagSet("batch-verify", flag.ExitOnError)
	input := fs.String("input", "", "path to JSON array of eBPF programs")
	modeStr := fs.String("mode", "full", "verification mode: full|tnum_step|baseline")
	emitDir := fs.String("emit-dir", "", "optional directory to emit per-program Lean 4.37.0 certs")
	_ = fs.Parse(args)

	if *input == "" {
		fmt.Fprintln(os.Stderr, "--input is required")
		os.Exit(2)
	}
	raw, err := os.ReadFile(*input)
	if err != nil {
		fmt.Fprintf(os.Stderr, "read input: %v\n", err)
		os.Exit(1)
	}
	var progs []ebpf.Program
	if err := json.Unmarshal(raw, &progs); err != nil {
		fmt.Fprintf(os.Stderr, "decode programs json: %v\n", err)
		os.Exit(1)
	}
	mode := parseMode(*modeStr)
	if *emitDir != "" {
		if err := os.MkdirAll(*emitDir, 0o755); err != nil {
			fmt.Fprintf(os.Stderr, "mkdir emit-dir: %v\n", err)
			os.Exit(1)
		}
	}

	type itemOut struct {
		ebpf.VerifyResult
		VerifyLatencyUs float64 `json:"verify_latency_us"`
		LeanCertPath    string  `json:"lean_cert_path,omitempty"`
	}
	results := make([]itemOut, 0, len(progs))
	const benchReps = 100
	for i := range progs {
		res := ebpf.Verify(&progs[i], mode)
		t0 := time.Now()
		for r := 0; r < benchReps; r++ {
			_ = ebpf.Verify(&progs[i], mode)
		}
		elapsedUs := float64(time.Since(t0).Nanoseconds()) / (1000.0 * float64(benchReps))
		certPath := ""
		if *emitDir != "" {
			certPath = filepath.Join(*emitDir, leanemit.SanitizeIdent(progs[i].Name)+".lean")
			if err := os.WriteFile(certPath, []byte(leanemit.EmitCertificate(res)), 0o644); err != nil {
				fmt.Fprintf(os.Stderr, "write cert %s: %v\n", certPath, err)
				os.Exit(1)
			}
		}
		results = append(results, itemOut{
			VerifyResult:    res,
			VerifyLatencyUs: elapsedUs,
			LeanCertPath:    certPath,
		})
	}
	enc := json.NewEncoder(os.Stdout)
	enc.SetIndent("", "  ")
	_ = enc.Encode(results)
}

type parityInput struct {
	Step32 []struct {
		V  uint32 `json:"v"`
		M  uint32 `json:"m"`
		Lo uint32 `json:"lo"`
	} `json:"step32"`
	Box64_32 []struct {
		V uint64 `json:"v"`
		M uint64 `json:"m"`
		A uint64 `json:"a64"`
		B uint64 `json:"b64"`
		L uint32 `json:"a32"`
		U uint32 `json:"b32"`
	} `json:"box64_32"`
	Reg5D []struct {
		Val    uint64 `json:"val"`
		Mask   uint64 `json:"mask"`
		Umin   uint64 `json:"umin"`
		Umax   uint64 `json:"umax"`
		Smin   int64  `json:"smin"`
		Smax   int64  `json:"smax"`
		U32Min uint32 `json:"u32_min"`
		U32Max uint32 `json:"u32_max"`
		S32Min int32  `json:"s32_min"`
		S32Max int32  `json:"s32_max"`
	} `json:"reg5d"`
	TnumAdd64 []struct {
		AV uint64 `json:"av"`
		AM uint64 `json:"am"`
		BV uint64 `json:"bv"`
		BM uint64 `json:"bm"`
	} `json:"tnum_add64"`
}

type parityOutput struct {
	Step32Y  []uint32 `json:"step32_y"`
	Step32Ok []int    `json:"step32_ok"`
	BoxNE    []int    `json:"box64_32_ne"`
	Reg5DNE  []int    `json:"reg5d_ne"`
	AddV     []uint64 `json:"add_v"`
	AddM     []uint64 `json:"add_m"`
}

func cmdParityCheck(args []string) {
	fs := flag.NewFlagSet("parity-check", flag.ExitOnError)
	input := fs.String("input", "", "path to parity vectors JSON")
	_ = fs.Parse(args)
	if *input == "" {
		fmt.Fprintln(os.Stderr, "--input is required")
		os.Exit(2)
	}
	raw, err := os.ReadFile(*input)
	if err != nil {
		fmt.Fprintf(os.Stderr, "read parity input: %v\n", err)
		os.Exit(1)
	}
	var in parityInput
	if err := json.Unmarshal(raw, &in); err != nil {
		fmt.Fprintf(os.Stderr, "decode parity input: %v\n", err)
		os.Exit(1)
	}
	out := parityOutput{
		Step32Y:  make([]uint32, len(in.Step32)),
		Step32Ok: make([]int, len(in.Step32)),
		BoxNE:    make([]int, len(in.Box64_32)),
		Reg5DNE:  make([]int, len(in.Reg5D)),
		AddV:     make([]uint64, len(in.TnumAdd64)),
		AddM:     make([]uint64, len(in.TnumAdd64)),
	}
	for i, s := range in.Step32 {
		y, ok := domain.TnumStep32(s.V, s.M, s.Lo)
		out.Step32Y[i] = y
		if ok {
			out.Step32Ok[i] = 1
		}
	}
	for i, b := range in.Box64_32 {
		if domain.Box64_32NonEmpty(b.V, b.M, b.A, b.B, b.L, b.U) {
			out.BoxNE[i] = 1
		}
	}
	for i, r := range in.Reg5D {
		st := domain.RegState5D{
			Tag:    domain.TagScalar,
			Tnum:   domain.Tnum64{Val: r.Val, Mask: r.Mask},
			Umin:   r.Umin,
			Umax:   r.Umax,
			Smin:   r.Smin,
			Smax:   r.Smax,
			U32Min: r.U32Min,
			U32Max: r.U32Max,
			S32Min: r.S32Min,
			S32Max: r.S32Max,
		}
		if domain.Reg5DNonEmpty(st) {
			out.Reg5DNE[i] = 1
		}
	}
	for i, a := range in.TnumAdd64 {
		res := domain.TnumAdd64(domain.Tnum64{Val: a.AV, Mask: a.AM}, domain.Tnum64{Val: a.BV, Mask: a.BM})
		out.AddV[i] = res.Val
		out.AddM[i] = res.Mask
	}
	_ = json.NewEncoder(os.Stdout).Encode(out)
}

func cmdBench(args []string) {
	fs := flag.NewFlagSet("bench", flag.ExitOnError)
	iters := fs.Int("iters", 100000, "number of 3-slab evaluations")
	_ = fs.Parse(args)

	n := *iters
	var hits int
	t0 := time.Now()
	var x uint64 = 0x9e3779b97f4a7c15
	for i := 0; i < n; i++ {
		x ^= x << 13
		x ^= x >> 7
		x ^= x << 17
		m := x
		v := (x * 0xbf58476d1ce4e5b9) &^ m
		lo := x >> 1
		hi := lo + (x & 0xFFFF)
		if domain.Box64_32NonEmpty(v, m, lo, hi, uint32(lo), uint32(hi)) {
			hits++
		}
	}
	elapsed := time.Since(t0)
	out := map[string]any{
		"iters":       n,
		"nonempty":    hits,
		"elapsed_ms":  float64(elapsed.Nanoseconds()) / 1e6,
		"ns_per_eval": float64(elapsed.Nanoseconds()) / float64(max(1, n)),
	}
	_ = json.NewEncoder(os.Stdout).Encode(out)
}

func cmdAuditCVEs(args []string) {
	fs := flag.NewFlagSet("audit-cves", flag.ExitOnError)
	_ = fs.Parse(args)

	// Self-contained Go regression check for all 8 historical CVE guards.
	checks := make([]map[string]any, 0, 8)

	// 1. CVE-2020-8835: hi32-guarded 64->32 projection refuses cross-hi32 narrowing
	st8835 := domain.NewScalarU64Range(0, (uint64(1)<<32)+1)
	fired8835 := domain.Proj64To32Guarded(&st8835)
	checks = append(checks, map[string]any{
		"cve":   "CVE-2020-8835",
		"cured": !fired8835 && st8835.U32Max == ^uint32(0),
	})

	// 2. CVE-2021-3490: ALU32 AND preserves sound 32-bit + zero-extended 64-bit bounds
	a3490 := domain.NewScalarU64Range(0, 0x1_0000_00FF)
	b3490 := domain.NewScalarConst(0x0F)
	r3490 := domain.ScalarAnd32(a3490, b3490, true)
	checks = append(checks, map[string]any{
		"cve":   "CVE-2021-3490",
		"cured": r3490.U32Max == 0x0F && r3490.Umax == 0x0F,
	})

	// 3. CVE-2021-31440: 32-bit bounds refinement does not corrupt 64-bit wrap-gap
	st31440 := domain.NewScalarU64Range(5, (uint64(1)<<32)+2)
	st31440.U32Min = 3
	st31440.U32Max = 4
	_, live31440, _ := domain.BoundsSync(st31440, true)
	checks = append(checks, map[string]any{
		"cve":   "CVE-2021-31440",
		"cured": !live31440 && domain.HasWrapGapEmpty(st31440),
	})

	// 4. CVE-2022-23222: *_OR_NULL pointer arithmetic prohibited
	checks = append(checks, map[string]any{
		"cve":   "CVE-2022-23222",
		"cured": !domain.TagPtrMapValueOrNull.SafeForPtrArith() && domain.TagPtrMapValue.SafeForPtrArith(),
	})

	// 5. CVE-2023-2163: reg_bounds_sync guarded by Reg5DNonEmpty prevents [umin, umax] inversion
	st2163 := domain.NewScalarTop()
	st2163.Tnum = domain.Tnum64{Val: 4, Mask: ^uint64(7)}
	st2163.Umin = 5
	st2163.Umax = 11
	_, live2163, _ := domain.BoundsSync(st2163, true)
	checks = append(checks, map[string]any{
		"cve":   "CVE-2023-2163",
		"cured": !live2163,
	})

	// 6. CVE-2024-41009 / arXiv:2611.23584 dead-path empty intersection pruned
	st41009 := domain.NewScalarTop()
	st41009.Tnum = domain.Tnum64{Val: 17179869185, Mask: 13835058072462032894}
	st41009.Umin = 4611686035607257087
	st41009.Umax = 4611686035607257088
	checks = append(checks, map[string]any{
		"cve":   "CVE-2024-41009",
		"cured": domain.NaiveNonEmpty(st41009) && !domain.Reg5DNonEmpty(st41009),
	})

	// 7. Carry-omitting tnum_add cured
	ta := domain.Tnum64{Val: 0, Mask: 1}
	tb := domain.Tnum64{Val: 1, Mask: 0}
	tsum := domain.TnumAdd64(ta, tb)
	checks = append(checks, map[string]any{
		"cve":   "TNUM-ADD-NOCARRY",
		"cured": tsum.Contains(1) && tsum.Contains(2) && tsum.WellFormed(),
	})

	// 8. Shift >= 64 UB rejected by verifier
	progShift := &ebpf.Program{
		Name: "cve_shift_ge64",
		Instructions: []ebpf.Instruction{
			{Op: ebpf.OpMov64Imm, Dst: 0, Imm: 1},
			{Op: ebpf.OpLsh64Imm, Dst: 0, Imm: 64},
			{Op: ebpf.OpExit},
		},
	}
	resShift := ebpf.Verify(progShift, ebpf.ModeFull)
	checks = append(checks, map[string]any{
		"cve":   "SHIFT-GE64-UB",
		"cured": resShift.Verdict == ebpf.VerdictUnsafe && resShift.Category == "SHIFT_UB",
	})

	enc := json.NewEncoder(os.Stdout)
	enc.SetIndent("", "  ")
	_ = enc.Encode(checks)
}

func parseMode(s string) ebpf.VerifyMode {
	switch s {
	case "baseline":
		return ebpf.ModeBaseline
	case "tnum_step":
		return ebpf.ModeTnumStep
	default:
		return ebpf.ModeFull
	}
}
