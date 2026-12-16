# SPDX-License-Identifier: MIT
"""Tests for the BPFCert Drop-In Python Shim & CLI (0 B GPU, Fail-Closed)."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from bpfcert import BPFCertViolationError, guard_ebpf_program, verify_program
from bpfcert.cli import main as cli_main
from bpfcert.cohorts import build_cohort_a, build_cohort_c


def test_guard_ebpf_program_safe_and_lean_cert(tmp_path: Path) -> None:
    prog = build_cohort_a()[0]
    out = guard_ebpf_program(prog, emit_lean_dir=tmp_path)
    assert out == prog
    rec = verify_program(prog, emit_lean_dir=tmp_path)
    assert rec["verdict"] == "SAFE"
    assert rec["lean_verified"] is True
    assert rec["lean_zero_axioms"] is True
    assert rec["lean_hash_bound_ok"] is True


def test_guard_ebpf_program_blocks_attack() -> None:
    atk = build_cohort_c()[0]
    with pytest.raises(BPFCertViolationError) as exc_info:
        guard_ebpf_program(atk)
    assert exc_info.value.receipt["verdict"] != "SAFE"


def test_cli_verify_and_audit_cves(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    safe_json = tmp_path / "safe.json"
    safe_json.write_text(json.dumps(build_cohort_a()[0]), encoding="utf-8", newline="\n")
    rc_safe = cli_main(["verify", str(safe_json), "--json"])
    assert rc_safe == 0
    assert json.loads(capsys.readouterr().out)["receipts"][0]["verdict"] == "SAFE"

    atk_json = tmp_path / "attack.json"
    atk_json.write_text(json.dumps(build_cohort_c()[0]), encoding="utf-8", newline="\n")
    rc_atk = cli_main(["verify", str(atk_json), "--json"])
    assert rc_atk in {1, 2}
    _ = capsys.readouterr()

    rc_cve = cli_main(["audit-cves", "--json"])
    assert rc_cve == 0
    cve_data = json.loads(capsys.readouterr().out)
    assert cve_data["cve_count"] >= 8

    rc_sum = cli_main(["audit-summary", "--json"])
    assert rc_sum == 0
    assert isinstance(json.loads(capsys.readouterr().out), dict)
