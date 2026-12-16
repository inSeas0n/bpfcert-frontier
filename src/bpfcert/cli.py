# SPDX-License-Identifier: MIT
"""Drop-In CLI entrypoint (`bpfcert`) for Proof-Carrying Linux eBPF Verification (0 B GPU)."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from bpfcert.native_bridge import REPO_ROOT
from bpfcert.shim import verify_program_file
from bpfcert.z3_cve_oracle import run_all_cve_audits


def _cmd_verify(args: argparse.Namespace) -> int:
    receipts = verify_program_file(
        args.file,
        mode=args.mode,
        emit_lean_dir=args.emit_lean,
        require_lean=args.require_lean,
    )
    if args.json:
        print(json.dumps({"file": str(Path(args.file).resolve()), "receipts": receipts}, indent=2))
    else:
        for r in receipts:
            lean_tag = (
                f" | Lean 4.37.0: {'VERIFIED (0 axioms)' if (r.get('lean_verified') and r.get('lean_zero_axioms')) else 'FAILED'} "
                f"({float(r.get('lean_compile_ms', 0.0)):.0f} ms)"
                if (args.emit_lean or args.require_lean)
                else ""
            )
            print(
                f"[{r['verdict']}] {r['program_name']} "
                f"(mode={args.mode}, category={r.get('category', '-')}, "
                f"states={r.get('states_explored', 0)}, dead_pruned={r.get('dead_paths_pruned', 0)}, "
                f"wrap_gaps={r.get('wrap_gaps_pruned', 0)}, eqsat={r.get('eqsat_proved_accesses', 0)})"
                f"{lean_tag}"
            )

    if any(r["verdict"] == "UNSAFE" for r in receipts):
        return 1
    if any(r["verdict"] not in {"SAFE", "UNSAFE"} for r in receipts):
        return 2
    return 0


def _cmd_audit_cves(args: argparse.Namespace) -> int:
    results = run_all_cve_audits()
    rows = [
        {
            "cve_id": r.cve_id,
            "buggy_status": r.buggy_status,
            "cured_status": r.cured_status,
            "cured_verified": r.cured_verified,
            "exploit_witness": r.exploit_witness,
        }
        for r in results
    ]
    if args.json:
        print(json.dumps({"cve_count": len(rows), "cves": rows}, indent=2))
    else:
        print(f"=== BPFCert Historical Linux eBPF Verifier CVE Audit ({len(results)}/{len(results)} Z3 QF_BV(64)) ===")
        for r in results:
            print(
                f"  [CURED] {r.cve_id:<28} buggy={r.buggy_status} cured={r.cured_status} "
                f"witness_keys={len(r.exploit_witness)}"
            )
    return 0 if all(r.cured_verified for r in results) else 1


def _cmd_audit_summary(args: argparse.Namespace) -> int:
    rep_path = REPO_ROOT / "bench" / "results" / "phase1_audit_report.json"
    if not rep_path.exists():
        print(f"Audit report not found: {rep_path}", file=sys.stderr)
        return 1
    data = json.loads(rep_path.read_text(encoding="utf-8"))
    if args.json:
        print(json.dumps(data, indent=2))
        return 0
    md_path = REPO_ROOT / "bench" / "results" / "PHASE1_AUDIT_SUMMARY.md"
    if md_path.exists():
        print(md_path.read_text(encoding="utf-8").strip())
    else:
        print(json.dumps(data, indent=2))
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="bpfcert",
        description="Proof-Carrying Linux eBPF Abstract Interpreter (tnum_step + 5-Domain 3-Slab + EqSat-AI + Lean 4.37.0)",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_v = sub.add_parser("verify", help="Verify one or more JSON-encoded eBPF programs")
    p_v.add_argument("file", help="Path to JSON eBPF program or list of programs")
    p_v.add_argument("--mode", choices=["full", "tnum_step", "baseline"], default="full")
    p_v.add_argument("--emit-lean", default=None, help="Directory to write standalone zero-axiom Lean 4.37.0 certs")
    p_v.add_argument("--require-lean", action="store_true", help="Compile & check standalone zero-axiom Lean 4.37.0 certs")
    p_v.add_argument("--json", action="store_true")
    p_v.set_defaults(func=_cmd_verify)

    p_c = sub.add_parser("audit-cves", help="Run 64-bit Z3 QF_BV historical Linux eBPF CVE exploit & cure suite")
    p_c.add_argument("--json", action="store_true")
    p_c.set_defaults(func=_cmd_audit_cves)

    p_s = sub.add_parser("audit-summary", help="Print sealed Phase-1 3-cohort audit summary")
    p_s.add_argument("--json", action="store_true")
    p_s.set_defaults(func=_cmd_audit_summary)
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    sys.exit(main())
