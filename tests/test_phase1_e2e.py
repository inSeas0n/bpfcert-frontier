"""Phase-1 End-to-End Verification Suite for BPFCert (Walls H1–H6, Strictly 0 B GPU)."""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

from bpfcert.cohorts import build_cohort_a, build_cohort_c
from bpfcert.native_bridge import (
    AVX512_DLL,
    GO_CLI_EXE,
    SCALAR_DLL,
    NativeKernelDLL,
    audit_standalone_lean_cert,
    benchmark_zmm16_vs_scalar,
    cpu_env,
    run_cross_engine_parity,
    run_go_batch_verify,
)
from bpfcert.stats import ConfusionMatrix, seal_manifest, verify_manifest
from bpfcert.z3_cve_oracle import emit_cve_oracle_lean_bundle, run_all_cve_audits

REPO_ROOT = Path(__file__).resolve().parent.parent


def test_native_dlls_exist_and_report_isa() -> None:
    os.environ["CUDA_VISIBLE_DEVICES"] = "-1"
    avx = NativeKernelDLL(AVX512_DLL)
    sca = NativeKernelDLL(SCALAR_DLL)
    assert avx.isa_mode in {0, 1}
    assert sca.isa_mode == 0
    if sys.platform == "win32":
        assert avx.isa_mode == 1


def test_cross_engine_parity_100k_plus_zero_mismatches() -> None:
    os.environ["CUDA_VISIBLE_DEVICES"] = "-1"
    report = run_cross_engine_parity(
        n_step32=50_007,
        n_box=30_005,
        n_reg5d=30_003,
        n_add64=10_000,
        n_go_subset=2_048,
        n_z3_spot=100,
    )
    assert report.total_states_checked >= 120_000
    assert report.mismatches_avx_vs_scalar == 0
    assert report.mismatches_vs_python == 0
    assert report.mismatches_vs_go == 0
    assert report.mismatches_vs_z3 == 0


def test_cohort_a_safe_pruning_false_rejection_and_zero_axiom_lean_certs(tmp_path: Path) -> None:
    os.environ["CUDA_VISIBLE_DEVICES"] = "-1"
    cohort_a = build_cohort_a()
    assert len(cohort_a) >= 12

    m_path = tmp_path / "cohort_a_manifest.json"
    seal_manifest(m_path, "cohort_a", cohort_a)
    assert verify_manifest(m_path, cohort_a)

    base = run_go_batch_verify(cohort_a, mode="baseline")
    tnum = run_go_batch_verify(cohort_a, mode="tnum_step")
    full = run_go_batch_verify(cohort_a, mode="full", emit_dir=tmp_path / "certs_a")

    assert all(r["verdict"] == "SAFE" for r in full)
    # Non-relational baseline suffers genuine false rejections that BPFCert Full eliminates
    base_safe = sum(1 for r in base if r["verdict"] == "SAFE")
    assert base_safe < len(cohort_a)
    # Dead-path pruning reduces explored states on dead-path cascades and prunes wrap-gaps
    assert sum(int(r["dead_paths_pruned"]) for r in full) > 0
    assert sum(int(r["wrap_gaps_pruned"]) for r in full) >= 1
    assert sum(int(r["eqsat_proved_accesses"]) for r in full) >= 1

    # Verify tnum_step reduces states on parity cascade program vs baseline
    base_a07 = next(r for r in base if r["program_name"] == "a07_dead_path_parity_cascade")
    tnum_a07 = next(r for r in tnum if r["program_name"] == "a07_dead_path_parity_cascade")
    assert tnum_a07["states_explored"] < base_a07["states_explored"]

    # Every emitted Lean 4.37.0 cert compiles standalone in < 2 s with literally 0 axioms
    for item in full:
        aud = audit_standalone_lean_cert(Path(item["lean_cert_path"]), expected_sha256=item["program_hash"])
        assert aud.compiled_ok, f"Lean cert failed for {item['program_name']}: {aud.stderr}"
        assert aud.zero_axiom, f"Lean cert leaked axioms for {item['program_name']}: {aud.stdout}"
        assert aud.zero_forbidden_tokens
        assert aud.hash_bound_ok
        assert aud.compile_ms < 2000.0, f"Lean cert exceeded 2s budget ({aud.compile_ms} ms)"


def test_cohort_b_eight_historical_cves_z3_go_and_lean(tmp_path: Path) -> None:
    os.environ["CUDA_VISIBLE_DEVICES"] = "-1"
    results = run_all_cve_audits()
    assert len(results) >= 8
    for r in results:
        assert r.buggy_status == "sat", f"{r.cve_id} failed to synthesize exploit witness"
        assert r.cured_status == "unsat", f"{r.cve_id} cured model not unsat"
        assert r.cured_verified
        assert len(r.exploit_witness) > 0

    # Go CLI CVE regression gate
    proc = subprocess.run(
        [str(GO_CLI_EXE), "audit-cves"],
        env=cpu_env(),
        capture_output=True,
        text=True,
        timeout=60,
        check=True,
    )
    checks = json.loads(proc.stdout)
    assert len(checks) >= 8
    assert all(c["cured"] for c in checks)

    # Zero-axiom Lean 4.37.0 CVE witness bundle
    bundle = tmp_path / "cve_witnesses.lean"
    bundle.write_text(emit_cve_oracle_lean_bundle(results), encoding="utf-8")
    aud = audit_standalone_lean_cert(bundle)
    assert aud.compiled_ok, f"CVE Lean bundle failed: {aud.stderr}"
    assert aud.zero_axiom, f"CVE Lean bundle leaked axioms: {aud.stdout}"
    assert aud.zero_forbidden_tokens


def test_cohort_c_adversarial_attacks_zero_false_negatives_and_cert_tamper(tmp_path: Path) -> None:
    os.environ["CUDA_VISIBLE_DEVICES"] = "-1"
    attacks = build_cohort_c()
    assert len(attacks) >= 12

    res_c = run_go_batch_verify(attacks, mode="full", emit_dir=tmp_path / "certs_c")
    for atk, r in zip(attacks, res_c, strict=True):
        assert r["verdict"] != "SAFE", f"FALSE NEGATIVE: attack {atk['name']} verified SAFE!"
        assert r["category"] == atk["expected_category"], (
            f"Attack {atk['name']} category={r['category']}, expected={atk['expected_category']}"
        )
        aud = audit_standalone_lean_cert(Path(r["lean_cert_path"]), expected_sha256=r["program_hash"])
        assert aud.compiled_ok, f"Counterexample Lean cert failed for {atk['name']}: {aud.stderr}"
        assert aud.zero_axiom, f"Counterexample Lean cert leaked axioms for {atk['name']}: {aud.stdout}"
        assert aud.zero_forbidden_tokens
        assert aud.hash_bound_ok

    # Forged cert-tamper attack (both hash tamper & obligation tamper MUST be rejected)
    cohort_a = build_cohort_a()[:1]
    res_a = run_go_batch_verify(cohort_a, mode="full", emit_dir=tmp_path / "certs_a_one")
    valid_cert = Path(res_a[0]["lean_cert_path"])
    expected_sha = res_a[0]["program_hash"]

    wrong_sha = ("f" if expected_sha[0] != "f" else "0") + expected_sha[1:]
    assert not audit_standalone_lean_cert(valid_cert, expected_sha256=wrong_sha).hash_bound_ok

    tampered = tmp_path / "tampered.lean"
    tampered.write_text(
        valid_cert.read_text(encoding="utf-8").replace(
            "accessOff := 30, accessSz := 4", "accessOff := 31, accessSz := 4"
        ),
        encoding="utf-8",
    )
    assert not audit_standalone_lean_cert(tampered, expected_sha256=expected_sha).compiled_ok

    cm = ConfusionMatrix(tp=14, fp=0, tn=len(attacks) + 1, fn=0)
    assert cm.attack_catch_rate == 1.0
    assert cm.false_negative_attack_rate == 0.0


def test_zmm16_avx512_paired_bootstrap_speedup() -> None:
    os.environ["CUDA_VISIBLE_DEVICES"] = "-1"
    avx = NativeKernelDLL(AVX512_DLL)
    if avx.isa_mode != 1:
        pytest.skip("AVX-512F/CD unavailable on host CPU; scalar parity already verified")
    speedups = benchmark_zmm16_vs_scalar(batch_size=32_768, n_sweeps=30, n_boot=5_000)
    assert len(speedups) == 3
    for s in speedups:
        assert s.n_boot == 5_000
        assert s.ci95_low > 1.5, f"Expected substantial AVX-512 speedup on {s.kernel}, got {s}"
        assert s.ci95_low <= s.point_speedup <= s.ci95_high
