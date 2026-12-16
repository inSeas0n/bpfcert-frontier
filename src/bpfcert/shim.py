# SPDX-License-Identifier: MIT
"""Drop-In Python Verification Shim for BPFCert (Go 5-Domain + EqSat-AI + Zero-Axiom Lean 4.37.0)."""

from __future__ import annotations

import json
import tempfile
from pathlib import Path
from typing import Any

from bpfcert.native_bridge import audit_standalone_lean_cert, run_go_batch_verify


class BPFCertViolationError(RuntimeError):
    """Raised by `guard_ebpf_program` when an eBPF program is UNSAFE or UNSUPPORTED_FAIL_CLOSED."""

    def __init__(self, message: str, receipt: dict[str, Any]) -> None:
        super().__init__(message)
        self.receipt = receipt


def verify_program(
    program: dict[str, Any],
    *,
    mode: str = "full",
    emit_lean_dir: str | Path | None = None,
    require_lean: bool = False,
) -> dict[str, Any]:
    """Verify a single structured eBPF program dict (0 B GPU, fail-closed)."""
    do_lean = require_lean or (emit_lean_dir is not None)
    if do_lean:
        with tempfile.TemporaryDirectory(prefix="bpfcert_lean_") as tmp_dir:
            out_dir = Path(emit_lean_dir).resolve() if emit_lean_dir is not None else Path(tmp_dir)
            results = run_go_batch_verify([program], mode=mode, emit_dir=out_dir)
            rec = dict(results[0])
            cert_path = rec.get("lean_cert_path", "")
            if cert_path and Path(cert_path).exists():
                aud = audit_standalone_lean_cert(
                    Path(cert_path),
                    expected_sha256=str(rec.get("program_hash", "")) or None,
                )
                rec["lean_verified"] = aud.compiled_ok
                rec["lean_zero_axioms"] = aud.zero_axiom
                rec["lean_compile_ms"] = aud.compile_ms
                rec["lean_hash_bound_ok"] = aud.hash_bound_ok
                if not (aud.compiled_ok and aud.zero_axiom and aud.hash_bound_ok):
                    raise RuntimeError(
                        f"Lean 4.37.0 zero-axiom gate failed for {rec.get('program_name')}: {aud.stderr}"
                    )
            return rec
    results = run_go_batch_verify([program], mode=mode)
    return dict(results[0])


def verify_program_file(
    json_path: str | Path,
    *,
    mode: str = "full",
    emit_lean_dir: str | Path | None = None,
    require_lean: bool = False,
) -> list[dict[str, Any]]:
    """Verify one eBPF program dict or a JSON list of eBPF programs from disk."""
    path = Path(json_path).resolve()
    raw = json.loads(path.read_text(encoding="utf-8"))
    programs = raw if isinstance(raw, list) else [raw]
    return [
        verify_program(p, mode=mode, emit_lean_dir=emit_lean_dir, require_lean=require_lean)
        for p in programs
    ]


def guard_ebpf_program(
    program: dict[str, Any],
    *,
    mode: str = "full",
    emit_lean_dir: str | Path | None = None,
    require_lean: bool = False,
) -> dict[str, Any]:
    """1-line Drop-In eBPF loader gate: returns `program` iff SAFE, else raises BPFCertViolationError."""
    rec = verify_program(
        program,
        mode=mode,
        emit_lean_dir=emit_lean_dir,
        require_lean=require_lean,
    )
    if rec.get("verdict") != "SAFE":
        raise BPFCertViolationError(
            f"BPFCert blocked eBPF load: {rec.get('program_name')}={rec.get('verdict')} "
            f"(category={rec.get('category')}, reason={rec.get('reason')})",
            receipt=rec,
        )
    return program
