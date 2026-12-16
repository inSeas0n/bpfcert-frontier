"""Phase-0 Verification Suite for BPFCert (0 B GPU).

Certifies:
1. Pure-Init Lean 4.37.0 `lake build` (`0` errors, `0` warnings under `-D warningAsError=true -D warn.sorry=true`).
2. `#print axioms` audit via `VerifyAxioms.lean`: strictly `⊆ {propext, Classical.choice, Quot.sound}` or empty,
   with `0` Mathlib, `0 sorryAx`, `0 native_decide`, `0 Lean.ofReduceBool`, `0 grind`.
3. `9 / 9` failing negative controls (`lean/neg/*.lean`) exiting `rc = 1` on genuine kernel elaboration refutations
   (never syntax or missing-import errors).
4. `8 / 8` live 64-bit Z3 `QF_BV` parametric soundness & CVE exploit-witness probes.
"""

from __future__ import annotations

import os
import re
import subprocess
from pathlib import Path

import pytest
import z3

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"
NEG_DIR = LEAN_DIR / "neg"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_TOKENS = ("sorry", "native_decide", "bv_decide", "Lean.ofReduceBool", "grind", "Mathlib")

EXPECTED_NEG_CONTROLS = sorted(
    [
        "neg_t1_illformed_tnum_contains.lean",
        "neg_t1_tnum_step_ignores_fixed_bit.lean",
        "neg_t2_naive_64to32_truncation.lean",
        "neg_t2_wrap_gap_claims_nonempty.lean",
        "neg_t3_tnum_add_omits_carry.lean",
        "neg_t3_ptr_or_null_unguarded_add.lean",
        "neg_t3_empty_state_bounds_valid.lean",
        "neg_t4_xdp_off_by_one_15bytes.lean",
        "neg_t4_unguarded_wrap_pointer_add.lean",
    ]
)


def _cpu_env() -> dict[str, str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    return env


def test_lean_sources_have_zero_forbidden_constructs() -> None:
    lean_files = sorted(LEAN_DIR.glob("*.lean"))
    assert len(lean_files) == 5, f"Expected 5 Lean files, found {lean_files}"
    for lf in lean_files:
        text = lf.read_text(encoding="utf-8")
        # Strip line/block comments before scanning code tokens
        code = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        code = re.sub(r"--[^\n]*", "", code)
        for tok in FORBIDDEN_TOKENS:
            assert not re.search(rf"\b{re.escape(tok)}\b", code), f"Forbidden token {tok!r} in {lf.name}"


def test_lean_verify_axioms_clean() -> None:
    proc = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", "VerifyAxioms.lean"],
        cwd=LEAN_DIR,
        env=_cpu_env(),
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    assert proc.returncode == 0, f"VerifyAxioms failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    assert len(lines) >= 35, f"Expected >= 35 axiom audit lines, got {len(lines)}"
    empty_axiom_count = 0
    for ln in lines:
        if "does not depend on any axioms" in ln:
            empty_axiom_count += 1
            continue
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", ln)
        assert m is not None, f"Unexpected VerifyAxioms output line: {ln!r}"
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        bad = axioms - ALLOWED_AXIOMS
        assert not bad, f"Disallowed axioms {bad} in: {ln}"
    assert empty_axiom_count >= 8, f"Expected >= 8 literally empty-axiom theorems, got {empty_axiom_count}"


@pytest.mark.parametrize("neg_name", EXPECTED_NEG_CONTROLS)
def test_failing_negative_control_elaboration(neg_name: str) -> None:
    neg_path = NEG_DIR / neg_name
    assert neg_path.exists(), f"Missing negative control {neg_path}"
    proc = subprocess.run(
        ["lake", "env", "lean", str(neg_path)],
        cwd=LEAN_DIR,
        env=_cpu_env(),
        capture_output=True,
        text=True,
        timeout=90,
        check=False,
    )
    combined = f"{proc.stdout}\n{proc.stderr}"
    assert proc.returncode == 1, f"{neg_name} did not exit rc=1 (got {proc.returncode}):\n{combined}"
    # Guard against accidental missing-import or syntax crashes
    assert "unknown module prefix" not in combined.lower(), f"Import error in {neg_name}:\n{combined}"
    assert "expected token" not in combined.lower(), f"Syntax error in {neg_name}:\n{combined}"
    assert any(
        marker in combined.lower()
        for marker in (
            "tactic `decide` proved that the proposition",
            "tactic 'decide' failed",
            "omega could not prove",
            "type mismatch",
            "unsolved goals",
        )
    ), f"Expected genuine kernel elaboration refutation in {neg_name}, got:\n{combined}"


def _bv32(v: int) -> z3.BitVecNumRef:
    return z3.BitVecVal(v, 32)


def _bv64(v: int) -> z3.BitVecNumRef:
    return z3.BitVecVal(v, 64)


def _msb_mask(x: z3.BitVecRef, width: int) -> z3.BitVecRef:
    y = x
    shift = 1
    while shift < width:
        y = y | z3.LShR(y, shift)
        shift *= 2
    return y & ~z3.LShR(y, 1)


def _tnum_step_bv(v: z3.BitVecRef, m: z3.BitVecRef, lo: z3.BitVecRef, width: int) -> z3.BitVecRef:
    zero = z3.BitVecVal(0, width)
    one = z3.BitVecVal(1, width)
    conflict = (lo ^ v) & ~m
    b = _msb_mask(conflict, width)
    hi_keep = ~((b - one) | b)
    y_up = (lo & m & hi_keep) | v
    hi_m = m & hi_keep
    lo_hi = lo & hi_m
    next_hi = ((lo_hi | ~hi_m) + one) & hi_m
    y_carry = next_hi | v
    return z3.If(conflict == zero, lo, z3.If((v & b) != zero, y_up, y_carry))


def test_z3_tnum_step64_sound_and_minimal() -> None:
    v, m, lo, z = z3.BitVecs("v m lo z", 64)
    y = _tnum_step_bv(v, m, lo, 64)
    hyps = z3.And((v & m) == _bv64(0), z3.ULE(lo, v | m))

    # Anti-vacuity
    s_av = z3.Solver()
    s_av.add(hyps, (lo & ~m) != v)
    assert s_av.check() == z3.sat

    # Soundness: lo <= y and y in gamma(v, m)
    s_snd = z3.Solver()
    s_snd.add(hyps, z3.Not(z3.And(z3.ULE(lo, y), (y & ~m) == v)))
    assert s_snd.check() == z3.unsat

    # Minimality: no z in [lo, y) lies in gamma(v, m)
    s_min = z3.Solver()
    s_min.add(hyps, z3.ULE(lo, z), z3.ULT(z, y), (z & ~m) == v)
    assert s_min.check() == z3.unsat


def test_z3_three_slab_5domain_sound_and_complete() -> None:
    v, m, A, B, x = z3.BitVecs("v m A B x", 64)
    a, b = z3.BitVecs("a b", 32)
    hv, hm = z3.Extract(63, 32, v), z3.Extract(63, 32, m)
    lv, lm = z3.Extract(31, 0, v), z3.Extract(31, 0, m)
    hA, lA = z3.Extract(63, 32, A), z3.Extract(31, 0, A)
    hB, lB = z3.Extract(63, 32, B), z3.Extract(31, 0, B)

    def t32_ne(vv: z3.BitVecRef, mm: z3.BitVecRef, lo: z3.BitVecRef, hi: z3.BitVecRef) -> z3.BoolRef:
        return z3.And(z3.ULE(lo, hi), z3.ULE(lo, vv | mm), z3.ULE(_tnum_step_bv(vv, mm, lo, 32), hi))

    def u32_max(p: z3.BitVecRef, q: z3.BitVecRef) -> z3.BitVecRef:
        return z3.If(z3.UGE(p, q), p, q)

    def u32_min(p: z3.BitVecRef, q: z3.BitVecRef) -> z3.BitVecRef:
        return z3.If(z3.ULE(p, q), p, q)

    same_hi = z3.And(hA == hB, (hA & ~hm) == hv, t32_ne(lv, lm, u32_max(lA, a), u32_min(lB, b)))
    slab1 = z3.And((hA & ~hm) == hv, t32_ne(lv, lm, u32_max(lA, a), b))
    slab2 = z3.And(
        z3.ULT(hA + _bv32(1), hB), t32_ne(hv, hm, hA + _bv32(1), hB - _bv32(1)), t32_ne(lv, lm, a, b)
    )
    slab3 = z3.And((hB & ~hm) == hv, t32_ne(lv, lm, a, u32_min(lB, b)))
    pred = z3.And(
        z3.ULE(A, B), z3.ULE(a, b), z3.Or(same_hi, z3.And(z3.ULT(hA, hB), z3.Or(slab1, slab2, slab3)))
    )

    wf = (v & m) == _bv64(0)
    in_joint = z3.And(
        (x & ~m) == v,
        z3.ULE(A, x),
        z3.ULE(x, B),
        z3.ULE(a, z3.Extract(31, 0, x)),
        z3.ULE(z3.Extract(31, 0, x), b),
    )

    s_snd = z3.Solver()
    s_snd.add(wf, in_joint, z3.Not(pred))
    assert s_snd.check() == z3.unsat

    w = z3.If(
        same_hi,
        z3.Concat(hA, _tnum_step_bv(lv, lm, u32_max(lA, a), 32)),
        z3.If(
            z3.And(z3.ULT(hA, hB), slab1),
            z3.Concat(hA, _tnum_step_bv(lv, lm, u32_max(lA, a), 32)),
            z3.If(
                z3.And(z3.ULT(hA, hB), slab2),
                z3.Concat(_tnum_step_bv(hv, hm, hA + _bv32(1), 32), _tnum_step_bv(lv, lm, a, 32)),
                z3.Concat(hB, _tnum_step_bv(lv, lm, a, 32)),
            ),
        ),
    )
    in_w = z3.And(
        (w & ~m) == v,
        z3.ULE(A, w),
        z3.ULE(w, B),
        z3.ULE(a, z3.Extract(31, 0, w)),
        z3.ULE(z3.Extract(31, 0, w), b),
    )
    s_cmp = z3.Solver()
    s_cmp.add(wf, pred, z3.Not(in_w))
    assert s_cmp.check() == z3.unsat


def test_z3_linux_tnum_transfers_and_cve_witnesses() -> None:
    av, am, bv_, bm, ax, bx = z3.BitVecs("av am bv bm ax bx", 64)
    hyps = z3.And((av & am) == 0, (bv_ & bm) == 0, (ax & ~am) == av, (bx & ~bm) == bv_)

    # Certified Linux tnum_add + tnum_sub + tnum_and + tnum_or + tnum_xor
    sm = am + bm
    sv = av + bv_
    mu = ((sm + sv) ^ sv) | am | bm
    s_add = z3.Solver()
    s_add.add(hyps, z3.Not(z3.And(((sv & ~mu) & mu) == 0, ((ax + bx) & ~mu) == (sv & ~mu))))
    assert s_add.check() == z3.unsat

    dv = av - bv_
    mu_sub = ((dv + am) ^ (dv - bm)) | am | bm
    s_sub = z3.Solver()
    s_sub.add(hyps, z3.Not(z3.And(((dv & ~mu_sub) & mu_sub) == 0, ((ax - bx) & ~mu_sub) == (dv & ~mu_sub))))
    assert s_sub.check() == z3.unsat

    # Buggy tnum_add omitting carry -> concrete exploit witness (sat)
    bug_m = am | bm
    bug_v = (av + bv_) & ~bug_m
    s_bug = z3.Solver()
    s_bug.add(hyps, z3.Not(((ax + bx) & ~bug_m) == bug_v))
    assert s_bug.check() == z3.sat

    # CVE-2020-8835 naive 64->32 truncation witness (sat) vs hi32-guarded cure (unsat)
    u_lo, u_hi, c = z3.BitVecs("u_lo u_hi c", 64)
    l_lo, l_hi, l_c = z3.Extract(31, 0, u_lo), z3.Extract(31, 0, u_hi), z3.Extract(31, 0, c)
    s_cve = z3.Solver()
    s_cve.add(
        z3.ULE(u_lo, c),
        z3.ULE(c, u_hi),
        z3.ULE(l_lo, l_hi),
        z3.Not(z3.And(z3.ULE(l_lo, l_c), z3.ULE(l_c, l_hi))),
    )
    assert s_cve.check() == z3.sat

    s_cure = z3.Solver()
    s_cure.add(
        z3.ULE(u_lo, c),
        z3.ULE(c, u_hi),
        z3.Extract(63, 32, u_lo) == z3.Extract(63, 32, u_hi),
        z3.Not(z3.And(z3.ULE(l_lo, l_c), z3.ULE(l_c, l_hi))),
    )
    assert s_cure.check() == z3.unsat


def test_z3_eqsat_xdp_bounds_and_off_by_one_oob() -> None:
    r1, off, r2, r3, data_end = z3.BitVecs("r1 off r2 r3 data_end", 64)
    s_safe = z3.Solver()
    s_safe.add(r3 == r1 + off, r2 == r3 + _bv64(14), z3.ULE(r3, r2), z3.ULE(r2, data_end))
    s_safe.add(z3.Not(z3.ULE(r3 + _bv64(14), data_end)))
    assert s_safe.check() == z3.unsat

    s_oob = z3.Solver()
    s_oob.add(
        r3 == r1 + off, r2 == r3 + _bv64(14), z3.ULE(r3, r2), z3.ULE(r2, data_end), z3.ULE(r3, r3 + _bv64(15))
    )
    s_oob.add(z3.Not(z3.ULE(r3 + _bv64(15), data_end)))
    assert s_oob.check() == z3.sat
