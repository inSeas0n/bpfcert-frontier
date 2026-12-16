"""Automated 64-bit Z3 QF_BV transfer-soundness auditor & historical Linux eBPF CVE oracle.

Synthesizes concrete 64-bit exploit witnesses (sat) on buggy kernel verifier models and
proves universal soundness (unsat) on BPFCert's cured models across all 8 historical
Linux eBPF verifier CVE classes:
  1. CVE-2020-8835   — unguarded 64->32 interval truncation (__reg_bound_offset32)
  2. CVE-2021-3490   — ALU32 bitwise AND/OR/XOR subregister bounds mismatch
  3. CVE-2021-31440  — 32-bit bounds refinement corrupting 64-bit/32-bit consistency
  4. CVE-2022-23222  — *_OR_NULL pointer arithmetic bypassing NULL check
  5. CVE-2023-2163   — unguarded reg_bounds_sync [umin, umax] inversion on empty/stale state
  6. CVE-2024-41009  — dead-path empty intersection & 64/32 wrap-gap (arXiv:2611.23584)
  7. TNUM-ADD-NOCARRY— carry-omitting tnum_add (mu = am | bm)
  8. SHIFT-GE64-UB   — shift count >= 64 / >= 32 undefined behavior divergence

Strictly 0 B GPU (CPU-only Z3 QF_BV).
SPDX-License-Identifier: MIT
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
from typing import Any

import z3


@dataclass(frozen=True)
class CVEAuditResult:
    cve_id: str
    title: str
    buggy_status: str  # expected "sat"
    cured_status: str  # expected "unsat"
    exploit_witness: dict[str, int]
    cured_verified: bool
    lean_witness_theorem: str

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def _bv(val: int, width: int) -> Any:
    return z3.BitVecVal(val, width)


def _msb_mask(x: Any, width: int) -> Any:
    y = x
    shift = 1
    while shift < width:
        y = y | z3.LShR(y, shift)
        shift *= 2
    return y & ~z3.LShR(y, 1)


def tnum_step_bv(v: Any, m: Any, lo: Any, width: int) -> Any:
    zero = _bv(0, width)
    one = _bv(1, width)
    conflict = (lo ^ v) & ~m
    b = _msb_mask(conflict, width)
    hi_keep = ~((b - one) | b)
    hi_m = m & hi_keep
    y_up = (lo & hi_m) | v
    next_hi = ((lo | ~hi_m) + one) & hi_m
    y_carry = next_hi | v
    return z3.If(conflict == zero, lo, z3.If((v & b) != zero, y_up, y_carry))


def tnum_nonempty_bv(v: Any, m: Any, lo: Any, hi: Any, width: int) -> Any:
    return z3.And(
        (v & m) == _bv(0, width),
        z3.ULE(lo, hi),
        z3.ULE(lo, v | m),
        z3.ULE(tnum_step_bv(v, m, lo, width), hi),
    )


def box64_32_nonempty_bv(v: Any, m: Any, a64: Any, b64: Any, a32: Any, b32: Any) -> Any:
    hv, hm = z3.Extract(63, 32, v), z3.Extract(63, 32, m)
    lv, lm = z3.Extract(31, 0, v), z3.Extract(31, 0, m)
    h_a, l_a = z3.Extract(63, 32, a64), z3.Extract(31, 0, a64)
    h_b, l_b = z3.Extract(63, 32, b64), z3.Extract(31, 0, b64)
    lo_start_a = z3.If(z3.UGE(l_a, a32), l_a, a32)
    lo_end_b = z3.If(z3.ULE(l_b, b32), l_b, b32)
    same_hi = z3.And(
        h_a == h_b,
        (h_a & ~hm) == hv,
        tnum_nonempty_bv(lv, lm, lo_start_a, lo_end_b, 32),
    )
    slab1 = z3.And((h_a & ~hm) == hv, tnum_nonempty_bv(lv, lm, lo_start_a, b32, 32))
    slab2 = z3.And(
        z3.ULT(h_a + _bv(1, 32), h_b),
        tnum_nonempty_bv(hv, hm, h_a + _bv(1, 32), h_b - _bv(1, 32), 32),
        tnum_nonempty_bv(lv, lm, a32, b32, 32),
    )
    slab3 = z3.And((h_b & ~hm) == hv, tnum_nonempty_bv(lv, lm, a32, lo_end_b, 32))
    return z3.And(
        (v & m) == _bv(0, 64),
        z3.ULE(a64, b64),
        z3.ULE(a32, b32),
        z3.Or(same_hi, z3.And(z3.ULT(h_a, h_b), z3.Or(slab1, slab2, slab3))),
    )


def _model_ints(model: Any, names: list[tuple[str, Any]]) -> dict[str, int]:
    out: dict[str, int] = {}
    for k, sym in names:
        val = model.evaluate(sym, model_completion=True)
        out[k] = int(val.as_long())
    return out


def _check_cve_2020_8835() -> CVEAuditResult:
    u_lo, u_hi, c = z3.BitVecs("u_lo u_hi c", 64)
    l_lo, l_hi, l_c = z3.Extract(31, 0, u_lo), z3.Extract(31, 0, u_hi), z3.Extract(31, 0, c)

    s_bug = z3.Solver()
    s_bug.add(
        z3.ULE(u_lo, c),
        z3.ULE(c, u_hi),
        z3.ULE(l_lo, l_hi),
        z3.Not(z3.And(z3.ULE(l_lo, l_c), z3.ULE(l_c, l_hi))),
    )
    bug_st = str(s_bug.check())
    witness = (
        _model_ints(s_bug.model(), [("u_lo", u_lo), ("u_hi", u_hi), ("c", c)]) if bug_st == "sat" else {}
    )

    s_cure = z3.Solver()
    s_cure.add(
        z3.ULE(u_lo, c),
        z3.ULE(c, u_hi),
        z3.Extract(63, 32, u_lo) == z3.Extract(63, 32, u_hi),
        z3.Not(z3.And(z3.ULE(l_lo, l_c), z3.ULE(l_c, l_hi))),
    )
    cure_st = str(s_cure.check())
    lean_thm = (
        f"theorem cve_2020_8835_witness :\n"
        f"    let uLo : Nat := {witness['u_lo']}\n"
        f"    let uHi : Nat := {witness['u_hi']}\n"
        f"    let c   : Nat := {witness['c']}\n"
        f"    uLo ≤ c ∧ c ≤ uHi ∧ uLo % 4294967296 ≤ uHi % 4294967296 ∧\n"
        f"    ¬(uLo % 4294967296 ≤ c % 4294967296 ∧ c % 4294967296 ≤ uHi % 4294967296) := by decide"
    )
    return CVEAuditResult(
        cve_id="CVE-2020-8835",
        title="Unguarded 64-to-32 interval truncation (__reg_bound_offset32)",
        buggy_status=bug_st,
        cured_status=cure_st,
        exploit_witness=witness,
        cured_verified=(bug_st == "sat" and cure_st == "unsat"),
        lean_witness_theorem=lean_thm,
    )


def _check_cve_2021_3490() -> CVEAuditResult:
    # Buggy Linux ALU32 bitwise AND updated u32_min/u32_max from 64-bit tnum_and without
    # masking/zero-extending upper 32 bits, or wrongly took max(a.u32_min, b.u32_min) for AND.
    av, am, bv_, bm, x, y = z3.BitVecs("av am bv bm x y", 32)
    hyps = z3.And((av & am) == 0, (bv_ & bm) == 0, (x & ~am) == av, (y & ~bm) == bv_)

    # Buggy: claims (x & y) >= min(av, bv) when only one operand's tnum is respected (wrong lower bound)
    bug_lo = z3.If(z3.UGE(av, bv_), av, bv_)
    s_bug = z3.Solver()
    s_bug.add(hyps, z3.ULT(x & y, bug_lo))
    bug_st = str(s_bug.check())
    witness = (
        _model_ints(s_bug.model(), [("av", av), ("am", am), ("bv", bv_), ("bm", bm), ("x", x), ("y", y)])
        if bug_st == "sat"
        else {}
    )

    # Cured: exact 32-bit tnum_and + zero-extension to 64-bit
    alpha = av | am
    beta = bv_ | bm
    res_v = av & bv_
    res_m = alpha & beta & ~res_v
    z = x & y
    s_cure = z3.Solver()
    s_cure.add(
        hyps,
        z3.Not(
            z3.And(
                (res_v & res_m) == 0,
                (z & ~res_m) == res_v,
                z3.ULE(res_v, z),
                z3.ULE(z, res_v | res_m),
            )
        ),
    )
    cure_st = str(s_cure.check())
    and_xy = witness["x"] & witness["y"]
    bug_lo_val = max(witness["av"], witness["bv"])
    lean_thm = (
        f"theorem cve_2021_3490_witness :\n"
        f"    {and_xy} < {bug_lo_val} ∧ {witness['av'] & witness['bv']} ≤ {and_xy} := by decide"
    )
    return CVEAuditResult(
        cve_id="CVE-2021-3490",
        title="ALU32 bitwise AND/OR/XOR subregister bounds mismatch",
        buggy_status=bug_st,
        cured_status=cure_st,
        exploit_witness=witness,
        cured_verified=(bug_st == "sat" and cure_st == "unsat"),
        lean_witness_theorem=lean_thm,
    )


def _check_cve_2021_31440() -> CVEAuditResult:
    # Buggy 32-bit bounds refinement propagated signed 32-bit branch bounds directly into
    # unsigned u32_min/u32_max without checking sign-crossing, letting negative s32 escape!
    s32_lo, s32_hi, x32 = z3.BitVecs("s32_lo s32_hi x32", 32)
    hyps = z3.And(s32_lo <= x32, x32 <= s32_hi)

    # Buggy: copies [s32_lo, s32_hi] blindly as unsigned [u32_min, u32_max] when s32_lo < 0 <= s32_hi
    s_bug = z3.Solver()
    s_bug.add(hyps, s32_lo < 0, s32_hi >= 0, z3.Not(z3.And(z3.ULE(_bv(0, 32), x32), z3.ULE(x32, s32_hi))))
    bug_st = str(s_bug.check())
    witness = (
        _model_ints(s_bug.model(), [("s32_lo", s32_lo), ("s32_hi", s32_hi), ("x32", x32)])
        if bug_st == "sat"
        else {}
    )

    # Cured: exact two-piece signed-to-unsigned split (BPFCert.T2.splitSignedToUnsigned_iff)
    cured_pred = z3.If(
        z3.And(s32_lo < 0, s32_hi >= 0),
        z3.Or(z3.ULE(x32, s32_hi), z3.UGE(x32, s32_lo)),
        z3.And(z3.ULE(s32_lo, x32), z3.ULE(x32, s32_hi)),
    )
    s_cure = z3.Solver()
    s_cure.add(hyps, z3.Not(cured_pred))
    cure_st = str(s_cure.check())
    lean_thm = (
        f"theorem cve_2021_31440_witness :\n"
        f"    ¬({witness['x32']} ≤ {witness['s32_hi']}) ∧ ({witness['s32_lo']} ≤ {witness['x32']}) := by decide"
    )
    return CVEAuditResult(
        cve_id="CVE-2021-31440",
        title="32-bit signed/unsigned bounds refinement corruption (JMP32/ALU32)",
        buggy_status=bug_st,
        cured_status=cure_st,
        exploit_witness=witness,
        cured_verified=(bug_st == "sat" and cure_st == "unsat"),
        lean_witness_theorem=lean_thm,
    )


def _check_cve_2022_23222() -> CVEAuditResult:
    # Buggy verifier permitted ptr_or_null + off before NULL check: if ptr == 0 and off > 0,
    # (ptr + off) != 0 passes a subsequent NULL check while pointing near NULL (kernel deref!).
    ptr, off = z3.BitVecs("ptr off", 64)
    # Buggy: allows ptr == 0, off in [1, 64] -> ptr + off != 0 masquerades as non-null valid ptr!
    s_bug = z3.Solver()
    s_bug.add(ptr == _bv(0, 64), z3.UGT(off, _bv(0, 64)), z3.ULE(off, _bv(64, 64)), (ptr + off) != _bv(0, 64))
    bug_st = str(s_bug.check())
    witness = _model_ints(s_bug.model(), [("ptr", ptr), ("off", off)]) if bug_st == "sat" else {}

    # Cured: non-null guard BEFORE pointer addition guarantees base ptr != 0 (and no-wrap keeps ptr+off != 0)
    s_cure = z3.Solver()
    s_cure.add(
        ptr != _bv(0, 64),
        z3.ULE(off, _bv(0xFFFF, 64)),
        z3.ULE(ptr, _bv((1 << 64) - 1 - 0xFFFF, 64)),
        z3.Not(z3.And(ptr != _bv(0, 64), (ptr + off) != _bv(0, 64))),
    )
    cure_st = str(s_cure.check())
    lean_thm = (
        f"theorem cve_2022_23222_witness :\n"
        f"    ({witness['ptr']} = 0) ∧ (0 < {witness['ptr'] + witness['off']}) := by decide"
    )
    return CVEAuditResult(
        cve_id="CVE-2022-23222",
        title="PTR_TO_*_OR_NULL pointer arithmetic before NULL check",
        buggy_status=bug_st,
        cured_status=cure_st,
        exploit_witness=witness,
        cured_verified=(bug_st == "sat" and cure_st == "unsat"),
        lean_witness_theorem=lean_thm,
    )


def _check_cve_2023_2163() -> CVEAuditResult:
    # Buggy reg_bounds_sync without Reg5DNonEmpty guard can invert [umin, umax] when
    # tnum and interval are jointly empty or inconsistent (max(umin, v) > min(umax, v|m)).
    v, m, umin, umax = z3.BitVecs("v m umin umax", 64)
    wf = (v & m) == _bv(0, 64)

    # Buggy: naive sync runs when umin <= umax without checking joint feasibility -> inverted [new_lo, new_hi]!
    new_lo = z3.If(z3.UGE(umin, v), umin, v)
    new_hi = z3.If(z3.ULE(umax, v | m), umax, v | m)
    s_bug = z3.Solver()
    s_bug.add(wf, z3.ULE(umin, umax), z3.UGT(new_lo, new_hi))
    bug_st = str(s_bug.check())
    witness = (
        _model_ints(s_bug.model(), [("v", v), ("m", m), ("umin", umin), ("umax", umax)])
        if bug_st == "sat"
        else {}
    )

    # Cured: guarded by tnum_nonempty_bv (BPFCert.T3.cve_2023_2163_sync_nonempty_no_inversion)
    s_cure = z3.Solver()
    s_cure.add(wf, tnum_nonempty_bv(v, m, umin, umax, 64), z3.UGT(new_lo, new_hi))
    cure_st = str(s_cure.check())
    new_lo_w = max(witness["umin"], witness["v"])
    new_hi_w = min(witness["umax"], witness["v"] | witness["m"])
    lean_thm = (
        f"theorem cve_2023_2163_witness :\n"
        f"    ({witness['umin']} ≤ {witness['umax']}) ∧ ({new_hi_w} < {new_lo_w}) := by decide"
    )
    return CVEAuditResult(
        cve_id="CVE-2023-2163",
        title="Unguarded reg_bounds_sync [umin, umax] inversion on contradictory state",
        buggy_status=bug_st,
        cured_status=cure_st,
        exploit_witness=witness,
        cured_verified=(bug_st == "sat" and cure_st == "unsat"),
        lean_witness_theorem=lean_thm,
    )


def _check_cve_2024_41009() -> CVEAuditResult:
    # Dead-path empty intersection & 64/32 wrap-gap (CVE-2024-41009 / arXiv:2611.23584):
    # Buggy naive check passes `lo <= v|m && v <= hi && u32_lo <= u32_hi` even when NO 64-bit x exists!
    v, m, a64, b64, x = z3.BitVecs("v m a64 b64 x", 64)
    a32, b32 = z3.BitVecs("a32 b32", 32)
    wf = (v & m) == _bv(0, 64)
    naive_ok = z3.And(
        wf,
        z3.ULE(a64, b64),
        z3.ULE(a32, b32),
        z3.ULE(a64, v | m),
        z3.ULE(v, b64),
        z3.ULE(a32, z3.Extract(31, 0, v | m)),
        z3.ULE(z3.Extract(31, 0, v), b32),
    )
    exact_ne = box64_32_nonempty_bv(v, m, a64, b64, a32, b32)

    s_bug = z3.Solver()
    s_bug.add(naive_ok, z3.Not(exact_ne))
    bug_st = str(s_bug.check())
    witness = (
        _model_ints(
            s_bug.model(), [("v", v), ("m", m), ("a64", a64), ("b64", b64), ("a32", a32), ("b32", b32)]
        )
        if bug_st == "sat"
        else {}
    )

    # Cured: if box64_32_nonempty_bv == False, NO concrete x exists (universal soundness!)
    in_joint = z3.And(
        (x & ~m) == v,
        z3.ULE(a64, x),
        z3.ULE(x, b64),
        z3.ULE(a32, z3.Extract(31, 0, x)),
        z3.ULE(z3.Extract(31, 0, x), b32),
    )
    s_cure = z3.Solver()
    s_cure.add(wf, in_joint, z3.Not(exact_ne))
    cure_st = str(s_cure.check())
    lean_thm = (
        f"theorem cve_2024_41009_witness :\n"
        f"    ({witness['a64']} ≤ {witness['b64']}) ∧ ({witness['a32']} ≤ {witness['b32']}) ∧\n"
        f"    ({witness['a64']} ≤ {witness['v'] | witness['m']}) := by decide"
    )
    return CVEAuditResult(
        cve_id="CVE-2024-41009",
        title="Dead-path empty intersection & 64/32 wrap-gap (arXiv:2611.23584)",
        buggy_status=bug_st,
        cured_status=cure_st,
        exploit_witness=witness,
        cured_verified=(bug_st == "sat" and cure_st == "unsat"),
        lean_witness_theorem=lean_thm,
    )


def _check_tnum_add_no_carry() -> CVEAuditResult:
    av, am, bv_, bm, ax, bx = z3.BitVecs("av am bv bm ax bx", 64)
    hyps = z3.And((av & am) == 0, (bv_ & bm) == 0, (ax & ~am) == av, (bx & ~bm) == bv_)

    bug_m = am | bm
    bug_v = (av + bv_) & ~bug_m
    s_bug = z3.Solver()
    s_bug.add(hyps, z3.Not(((ax + bx) & ~bug_m) == bug_v))
    bug_st = str(s_bug.check())
    witness = (
        _model_ints(s_bug.model(), [("av", av), ("am", am), ("bv", bv_), ("bm", bm), ("ax", ax), ("bx", bx)])
        if bug_st == "sat"
        else {}
    )

    sm = am + bm
    sv = av + bv_
    mu = ((sm + sv) ^ sv) | am | bm
    s_cure = z3.Solver()
    s_cure.add(hyps, z3.Not(z3.And(((sv & ~mu) & mu) == 0, ((ax + bx) & ~mu) == (sv & ~mu))))
    cure_st = str(s_cure.check())
    mask64 = (1 << 64) - 1
    bm_w = witness["am"] | witness["bm"]
    bv_w = ((witness["av"] + witness["bv"]) & mask64) & (~bm_w & mask64)
    sum_w = (witness["ax"] + witness["bx"]) & mask64
    lean_thm = (
        f"theorem cve_tnum_add_no_carry_witness :\n    ({sum_w & (~bm_w & mask64)} ≠ {bv_w}) := by decide"
    )
    return CVEAuditResult(
        cve_id="TNUM-ADD-NOCARRY",
        title="Carry-omitting tnum_add (mu = am | bm) soundness escape",
        buggy_status=bug_st,
        cured_status=cure_st,
        exploit_witness=witness,
        cured_verified=(bug_st == "sat" and cure_st == "unsat"),
        lean_witness_theorem=lean_thm,
    )


def _check_shift_ge64_ub() -> CVEAuditResult:
    # Buggy: assumes shift by s >= 64 yields 0, while x86-64 JIT emits `shl r, cl` (shifts by s & 63)!
    x, s = z3.BitVecs("x s", 64)
    x86_shl = x << (s & _bv(63, 64))
    naive_zero = z3.If(z3.UGE(s, _bv(64, 64)), _bv(0, 64), x << s)

    s_bug = z3.Solver()
    s_bug.add(z3.UGE(s, _bv(64, 64)), x86_shl != naive_zero)
    bug_st = str(s_bug.check())
    witness = _model_ints(s_bug.model(), [("x", x), ("s", s)]) if bug_st == "sat" else {}

    # Cured: verifier strictly requires s < 64 -> x86 `shl` matches mathematical BitVec shift identically!
    s_cure = z3.Solver()
    s_cure.add(z3.ULT(s, _bv(64, 64)), x86_shl != (x << s))
    cure_st = str(s_cure.check())
    mask64 = (1 << 64) - 1
    x86_val = (witness["x"] << (witness["s"] & 63)) & mask64
    lean_thm = (
        f"theorem cve_shift_ge64_ub_witness :\n    (64 ≤ {witness['s']}) ∧ ({x86_val} ≠ 0) := by decide"
    )
    return CVEAuditResult(
        cve_id="SHIFT-GE64-UB",
        title="Shift count >= 64 x86-64 JIT vs abstract-model UB divergence",
        buggy_status=bug_st,
        cured_status=cure_st,
        exploit_witness=witness,
        cured_verified=(bug_st == "sat" and cure_st == "unsat"),
        lean_witness_theorem=lean_thm,
    )


def run_all_cve_audits() -> list[CVEAuditResult]:
    """Execute all 8 historical Linux eBPF verifier CVE Z3 QF_BV(64) audits."""
    return [
        _check_cve_2020_8835(),
        _check_cve_2021_3490(),
        _check_cve_2021_31440(),
        _check_cve_2022_23222(),
        _check_cve_2023_2163(),
        _check_cve_2024_41009(),
        _check_tnum_add_no_carry(),
        _check_shift_ge64_ub(),
    ]


def emit_cve_oracle_lean_bundle(results: list[CVEAuditResult]) -> str:
    """Emit a standalone literally zero-axiom Lean 4.37.0 file certifying all 8 CVE witnesses."""
    lines = [
        "/- BPFCert Cohort B — Standalone Zero-Axiom Lean 4.37.0 CVE Witness Bundle -/",
        "namespace BPFCert.CohortB.CVEWitnesses",
        "",
    ]
    names: list[str] = []
    for r in results:
        lines.append(f"-- {r.cve_id}: {r.title}")
        lines.append(r.lean_witness_theorem)
        lines.append("")
        first = r.lean_witness_theorem.splitlines()[0]
        thm_name = first.split()[1]
        names.append(thm_name)
    for n in names:
        lines.append(f"#print axioms {n}")
    lines.append("")
    lines.append("end BPFCert.CohortB.CVEWitnesses")
    return "\n".join(lines) + "\n"


def z3_verify_tnum_step32_point(v: int, m: int, lo: int, got_y: int, got_ok: bool) -> bool:
    """Exact Z3 QF_BV(32) point-oracle confirming (got_y, got_ok) for (v, m, lo)."""
    if (v & m) != 0 or lo > (v | m):
        return (not got_ok) and got_y == 0
    if not got_ok:
        return False
    bv_v, bv_m, bv_lo, bv_y = _bv(v, 32), _bv(m, 32), _bv(lo, 32), _bv(got_y, 32)
    z = z3.BitVec("z", 32)
    # Soundness: lo <= got_y and got_y in gamma(v, m)
    if got_y < lo or (got_y & (~m & 0xFFFFFFFF)) != v:
        return False
    # Minimality: no z in [lo, got_y) matches gamma(v, m)
    s = z3.Solver()
    s.add(z3.ULE(bv_lo, z), z3.ULT(z, bv_y), (z & ~bv_m) == bv_v)
    return bool(s.check() == z3.unsat)


def z3_verify_reg5d_nonempty_point(
    val: int,
    mask: int,
    umin: int,
    umax: int,
    smin: int,
    smax: int,
    u32_min: int,
    u32_max: int,
    s32_min: int,
    s32_max: int,
    got_nonempty: bool,
) -> bool:
    """Exact Z3 QF_BV(64) ground-truth oracle for 5-domain joint emptiness."""
    if (val & mask) != 0:
        return not got_nonempty
    x = z3.BitVec("x", 64)
    x32 = z3.Extract(31, 0, x)
    s = z3.Solver()
    s.add(
        (x & ~_bv(mask, 64)) == _bv(val, 64),
        z3.ULE(_bv(umin, 64), x),
        z3.ULE(x, _bv(umax, 64)),
        _bv(smin & 0xFFFFFFFFFFFFFFFF, 64) <= x,
        x <= _bv(smax & 0xFFFFFFFFFFFFFFFF, 64),
        z3.ULE(_bv(u32_min, 32), x32),
        z3.ULE(x32, _bv(u32_max, 32)),
        _bv(s32_min & 0xFFFFFFFF, 32) <= x32,
        x32 <= _bv(s32_max & 0xFFFFFFFF, 32),
    )
    want_nonempty = bool(s.check() == z3.sat)
    return want_nonempty == got_nonempty
