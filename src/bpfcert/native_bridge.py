"""Native C++20 AVX-512/Scalar DLL bridge, Go CLI driver, Lean 4.37.0 cert auditor,
100,000+ state cross-engine bit-exact parity check, and interleaved latency microbenchmark.

Strictly 0 B GPU (CUDA_VISIBLE_DEVICES='-1').
SPDX-License-Identifier: MIT
"""

from __future__ import annotations

import ctypes
import json
import os
import random
import re
import subprocess
import sys
import tempfile
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

from bpfcert.stats import BootstrapSpeedupResult, paired_bootstrap_speedup
from bpfcert.z3_cve_oracle import z3_verify_reg5d_nonempty_point, z3_verify_tnum_step32_point

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
BUILD_DIR = REPO_ROOT / "build"
_LIB_EXT = ".dll" if sys.platform == "win32" else ".so"
_EXE_EXT = ".exe" if sys.platform == "win32" else ""
AVX512_DLL = BUILD_DIR / f"bpfcert_avx512{_LIB_EXT}"
SCALAR_DLL = BUILD_DIR / f"bpfcert_scalar{_LIB_EXT}"
GO_CLI_EXE = BUILD_DIR / f"bpfcert{_EXE_EXT}"

FORBIDDEN_LEAN_TOKENS = ("sorry", "native_decide", "bv_decide", "Lean.ofReduceBool", "grind", "Mathlib")


def cpu_env() -> dict[str, str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    return env


class NativeKernelDLL:
    """Typed ctypes wrapper around bpfcert_avx512.dll or bpfcert_scalar.dll."""

    def __init__(self, dll_path: Path) -> None:
        if not dll_path.exists():
            raise FileNotFoundError(f"Native DLL not found: {dll_path}")
        self.path = dll_path.resolve()
        self._lib = ctypes.CDLL(str(self.path))

        self._lib.bpfcert_isa_mode.argtypes = []
        self._lib.bpfcert_isa_mode.restype = ctypes.c_int32

        u32p = ctypes.POINTER(ctypes.c_uint32)
        u64p = ctypes.POINTER(ctypes.c_uint64)
        i64p = ctypes.POINTER(ctypes.c_int64)
        i32p = ctypes.POINTER(ctypes.c_int32)
        u8p = ctypes.POINTER(ctypes.c_uint8)

        self._lib.bpfcert_tnum_step32_batch.argtypes = [u32p, u32p, u32p, u32p, u8p, ctypes.c_uint64]
        self._lib.bpfcert_tnum_step32_batch.restype = None

        self._lib.bpfcert_tnum_step64_batch.argtypes = [u64p, u64p, u64p, u64p, u8p, ctypes.c_uint64]
        self._lib.bpfcert_tnum_step64_batch.restype = None

        self._lib.bpfcert_box64_32_nonempty_batch.argtypes = [
            u32p,
            u32p,
            u32p,
            u32p,
            u32p,
            u32p,
            u32p,
            u32p,
            u32p,
            u32p,
            u8p,
            ctypes.c_uint64,
        ]
        self._lib.bpfcert_box64_32_nonempty_batch.restype = None

        self._lib.bpfcert_reg5d_nonempty_batch.argtypes = [
            u64p,
            u64p,
            u64p,
            u64p,
            i64p,
            i64p,
            u32p,
            u32p,
            i32p,
            i32p,
            u8p,
            ctypes.c_uint64,
        ]
        self._lib.bpfcert_reg5d_nonempty_batch.restype = None

        self._lib.bpfcert_tnum_add64_batch.argtypes = [u64p, u64p, u64p, u64p, u64p, u64p, ctypes.c_uint64]
        self._lib.bpfcert_tnum_add64_batch.restype = None

    @property
    def isa_mode(self) -> int:
        return int(self._lib.bpfcert_isa_mode())

    def tnum_step32_batch(self, v: Any, m: Any, lo: Any, out_y: Any, out_ok: Any, n: int) -> None:
        self._lib.bpfcert_tnum_step32_batch(v, m, lo, out_y, out_ok, ctypes.c_uint64(n))

    def box64_32_nonempty_batch(
        self,
        hv: Any,
        hm: Any,
        lv: Any,
        lm: Any,
        h_a: Any,
        l_a: Any,
        h_b: Any,
        l_b: Any,
        a: Any,
        b: Any,
        out_ne: Any,
        n: int,
    ) -> None:
        self._lib.bpfcert_box64_32_nonempty_batch(
            hv, hm, lv, lm, h_a, l_a, h_b, l_b, a, b, out_ne, ctypes.c_uint64(n)
        )

    def reg5d_nonempty_batch(
        self,
        val: Any,
        mask: Any,
        umin: Any,
        umax: Any,
        smin: Any,
        smax: Any,
        u32_min: Any,
        u32_max: Any,
        s32_min: Any,
        s32_max: Any,
        out_ne: Any,
        n: int,
    ) -> None:
        self._lib.bpfcert_reg5d_nonempty_batch(
            val,
            mask,
            umin,
            umax,
            smin,
            smax,
            u32_min,
            u32_max,
            s32_min,
            s32_max,
            out_ne,
            ctypes.c_uint64(n),
        )

    def tnum_add64_batch(self, av: Any, am: Any, bv: Any, bm: Any, out_v: Any, out_m: Any, n: int) -> None:
        self._lib.bpfcert_tnum_add64_batch(av, am, bv, bm, out_v, out_m, ctypes.c_uint64(n))


# =============================================================================
# Python Exact Reference Implementations (for 4-Way Bit-Exact Parity)
# =============================================================================


def py_tnum_step32(v: int, m: int, lo: int) -> tuple[int, bool]:
    mask32 = 0xFFFFFFFF
    if (v & m) != 0 or lo > (v | m):
        return (0, False)
    conflict = (lo ^ v) & (~m & mask32)
    if conflict == 0:
        return (lo, True)
    b = 1 << (conflict.bit_length() - 1)
    low_mask = (b - 1) | b
    hi_m = m & (~low_mask & mask32)
    if (v & b) != 0:
        return (((lo & hi_m) | v) & mask32, True)
    next_hi = (((lo | (~hi_m & mask32)) + 1) & hi_m) & mask32
    return ((next_hi | v) & mask32, True)


def py_tnum_nonempty32(v: int, m: int, lo: int, hi: int) -> bool:
    if lo > hi:
        return False
    y, ok = py_tnum_step32(v, m, lo)
    return ok and y <= hi


def py_box64_32_nonempty(v: int, m: int, a64: int, b64: int, a32: int, b32: int) -> bool:
    if (v & m) != 0 or a64 > b64 or a32 > b32:
        return False
    hv, hm = (v >> 32) & 0xFFFFFFFF, (m >> 32) & 0xFFFFFFFF
    lv, lm = v & 0xFFFFFFFF, m & 0xFFFFFFFF
    h_a, l_a = (a64 >> 32) & 0xFFFFFFFF, a64 & 0xFFFFFFFF
    h_b, l_b = (b64 >> 32) & 0xFFFFFFFF, b64 & 0xFFFFFFFF
    lo_start_a = max(l_a, a32)
    lo_end_b = min(l_b, b32)
    h_a_in = (h_a & (~hm & 0xFFFFFFFF)) == hv
    if h_a == h_b:
        return h_a_in and py_tnum_nonempty32(lv, lm, lo_start_a, lo_end_b)
    if h_a_in and py_tnum_nonempty32(lv, lm, lo_start_a, b32):
        return True
    if (
        h_a + 1 < h_b
        and py_tnum_nonempty32(hv, hm, h_a + 1, h_b - 1)
        and py_tnum_nonempty32(lv, lm, a32, b32)
    ):
        return True
    h_b_in = (h_b & (~hm & 0xFFFFFFFF)) == hv
    return h_b_in and py_tnum_nonempty32(lv, lm, a32, lo_end_b)


def _py_split_intersect(umin: int, umax: int, smin: int, smax: int, bits: int) -> list[tuple[int, int]]:
    if umin > umax or smin > smax:
        return []
    full_max = (1 << bits) - 1
    mask = full_max
    raw = [(0, smax), (smin & mask, full_max)] if (smin < 0 <= smax) else [(smin & mask, smax & mask)]
    out: list[tuple[int, int]] = []
    for plo, phi in raw:
        lo = max(umin, plo)
        hi = min(umax, phi)
        if lo <= hi:
            out.append((lo, hi))
    return out


def py_reg5d_nonempty(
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
) -> bool:
    if (val & mask) != 0:
        return False
    b64 = _py_split_intersect(umin, umax, smin, smax, 64)
    b32 = _py_split_intersect(u32_min, u32_max, s32_min, s32_max, 32)
    for a64, e64 in b64:
        for a32, e32 in b32:
            if py_box64_32_nonempty(val, mask, a64, e64, a32, e32):
                return True
    return False


def py_tnum_add64(av: int, am: int, bv: int, bm: int) -> tuple[int, int]:
    m64 = 0xFFFFFFFFFFFFFFFF
    if (av & am) != 0 or (bv & bm) != 0:
        return (0, m64)
    sm = (am + bm) & m64
    sv = (av + bv) & m64
    sigma = (sm + sv) & m64
    chi = sigma ^ sv
    mu = chi | am | bm
    return (sv & (~mu & m64), mu)


# =============================================================================
# Go CLI & Lean 4.37.0 Standalone Zero-Axiom Certificate Driver
# =============================================================================


def run_go_batch_verify(
    programs: list[dict[str, Any]],
    mode: str = "full",
    emit_dir: Path | None = None,
) -> list[dict[str, Any]]:
    if not GO_CLI_EXE.exists():
        raise FileNotFoundError(f"Go CLI binary not found: {GO_CLI_EXE}")
    with tempfile.TemporaryDirectory() as td:
        in_path = Path(td) / "programs.json"
        in_path.write_text(json.dumps(programs), encoding="utf-8")
        cmd = [str(GO_CLI_EXE), "batch-verify", "--input", str(in_path), "--mode", mode]
        if emit_dir is not None:
            emit_dir.mkdir(parents=True, exist_ok=True)
            cmd.extend(["--emit-dir", str(emit_dir)])
        proc = subprocess.run(cmd, env=cpu_env(), capture_output=True, text=True, timeout=120, check=False)
        if proc.returncode != 0:
            raise RuntimeError(f"bpfcert batch-verify failed (rc={proc.returncode}): {proc.stderr}")
        return list(json.loads(proc.stdout))


def run_go_parity_check(payload: dict[str, Any]) -> dict[str, Any]:
    if not GO_CLI_EXE.exists():
        raise FileNotFoundError(f"Go CLI binary not found: {GO_CLI_EXE}")
    with tempfile.TemporaryDirectory() as td:
        in_path = Path(td) / "parity.json"
        in_path.write_text(json.dumps(payload), encoding="utf-8")
        proc = subprocess.run(
            [str(GO_CLI_EXE), "parity-check", "--input", str(in_path)],
            env=cpu_env(),
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"bpfcert parity-check failed (rc={proc.returncode}): {proc.stderr}")
        return dict(json.loads(proc.stdout))


@dataclass(frozen=True)
class LeanCertAudit:
    cert_path: str
    compiled_ok: bool
    zero_axiom: bool
    zero_forbidden_tokens: bool
    hash_bound_ok: bool
    compile_ms: float
    stdout: str
    stderr: str

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def audit_standalone_lean_cert(cert_path: Path, expected_sha256: str | None = None) -> LeanCertAudit:
    """Compile a standalone Lean 4.37.0 cert and verify literally zero axioms + hash binding."""
    text = cert_path.read_text(encoding="utf-8")
    code = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    code = re.sub(r"--[^\n]*", "", code)
    zero_forbidden = all(re.search(rf"\b{re.escape(tok)}\b", code) is None for tok in FORBIDDEN_LEAN_TOKENS)

    hash_ok = True
    if expected_sha256 is not None:
        w = [int(expected_sha256[i * 16 : (i + 1) * 16], 16) for i in range(4)]
        hash_ok = (
            f'def programSha256Hex : String := "{expected_sha256}"' in text
            and f"def shaW0 : Nat := {w[0]}" in text
            and f"def shaW1 : Nat := {w[1]}" in text
            and f"def shaW2 : Nat := {w[2]}" in text
            and f"def shaW3 : Nat := {w[3]}" in text
        )

    t0 = time.perf_counter()
    proc = subprocess.run(
        ["lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", str(cert_path)],
        env=cpu_env(),
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    combined_out = proc.stdout
    zero_axiom = (
        proc.returncode == 0
        and "does not depend on any axioms" in combined_out
        and "depends on axioms:" not in combined_out
    )
    return LeanCertAudit(
        cert_path=str(cert_path),
        compiled_ok=(proc.returncode == 0),
        zero_axiom=zero_axiom,
        zero_forbidden_tokens=zero_forbidden,
        hash_bound_ok=hash_ok,
        compile_ms=round(elapsed_ms, 2),
        stdout=proc.stdout.strip(),
        stderr=proc.stderr.strip(),
    )


# =============================================================================
# 100,000+ State Cross-Engine Parity & Paired ZMM16 vs Scalar Microbenchmark
# =============================================================================


@dataclass(frozen=True)
class ParityReport:
    total_states_checked: int
    tnum_step32_states: int
    box64_32_states: int
    reg5d_states: int
    tnum_add64_states: int
    z3_spot_checks: int
    go_parity_states: int
    mismatches_avx_vs_scalar: int
    mismatches_vs_python: int
    mismatches_vs_go: int
    mismatches_vs_z3: int

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def run_cross_engine_parity(
    n_step32: int = 50_007,
    n_box: int = 30_005,
    n_reg5d: int = 30_003,
    n_add64: int = 10_000,
    n_go_subset: int = 4_096,
    n_z3_spot: int = 200,
    seed: int = 20261215,
) -> ParityReport:
    """Verify exact 0 bit-mismatches across C++ AVX-512, C++ scalar, Go, Python, and Z3 (>120k states)."""
    avx = NativeKernelDLL(AVX512_DLL)
    sca = NativeKernelDLL(SCALAR_DLL)
    assert avx.isa_mode in {0, 1} and sca.isa_mode == 0
    if sys.platform == "win32":
        assert avx.isa_mode == 1

    rng = random.Random(seed)
    mm_avx_sca = 0
    mm_py = 0
    mm_go = 0
    mm_z3 = 0

    # --- 1. tnum_step32 (50,007 states including non-multiple-of-16 tail & edge cases) ---
    v32 = (ctypes.c_uint32 * n_step32)()
    m32 = (ctypes.c_uint32 * n_step32)()
    lo32 = (ctypes.c_uint32 * n_step32)()
    edge_step32 = [
        (0, 0, 0),
        (0, 0, 1),
        (0, 0xFFFFFFFF, 0x80000000),
        (0x80000000, 0, 0),
        (0x80000000, 0, 0x80000000),
        (0x80000000, 0, 0x80000001),
        (1, 0xFFFFFFFE, 2),
        (4, 0xFFFFFFF8, 5),
        (1, 1, 0),
        (0xFFFFFFFF, 0, 0xFFFFFFFF),
        (0, 0x7FFFFFFF, 0x80000000),
        (0xAAAAAAAA, 0x55555555, 0x55555555),
    ]
    for i in range(n_step32):
        if i < len(edge_step32):
            v32[i], m32[i], lo32[i] = edge_step32[i]
        else:
            m = rng.getrandbits(32)
            v = rng.getrandbits(32) & (~m & 0xFFFFFFFF)
            if i % 101 == 0:
                v |= m & 1  # deliberate ill-formed
            v32[i], m32[i], lo32[i] = v, m, rng.getrandbits(32)

    y_avx, ok_avx = (ctypes.c_uint32 * n_step32)(), (ctypes.c_uint8 * n_step32)()
    y_sca, ok_sca = (ctypes.c_uint32 * n_step32)(), (ctypes.c_uint8 * n_step32)()
    avx.tnum_step32_batch(v32, m32, lo32, y_avx, ok_avx, n_step32)
    sca.tnum_step32_batch(v32, m32, lo32, y_sca, ok_sca, n_step32)
    for i in range(n_step32):
        if y_avx[i] != y_sca[i] or ok_avx[i] != ok_sca[i]:
            mm_avx_sca += 1
        py_y, py_ok = py_tnum_step32(v32[i], m32[i], lo32[i])
        if y_avx[i] != py_y or bool(ok_avx[i]) != py_ok:
            mm_py += 1

    # --- 2. box64_32_nonempty (30,005 states including wrap-gaps, same-hi, slab1/2/3) ---
    hv = (ctypes.c_uint32 * n_box)()
    hm = (ctypes.c_uint32 * n_box)()
    lv = (ctypes.c_uint32 * n_box)()
    lm = (ctypes.c_uint32 * n_box)()
    h_a = (ctypes.c_uint32 * n_box)()
    l_a = (ctypes.c_uint32 * n_box)()
    h_b = (ctypes.c_uint32 * n_box)()
    l_b = (ctypes.c_uint32 * n_box)()
    a32 = (ctypes.c_uint32 * n_box)()
    b32 = (ctypes.c_uint32 * n_box)()

    box_edge = [
        # Wrap-gap empty: u64 in [5, 2^32+2], u32 in [3, 4]
        (0, 0xFFFFFFFF, 0, 0xFFFFFFFF, 0, 5, 1, 2, 3, 4),
        # Neighboring witness 2^32+3 -> non-empty
        (0, 0xFFFFFFFF, 0, 0xFFFFFFFF, 0, 5, 1, 3, 3, 4),
        # Same hi32 empty
        (0, 0xFFFFFFFF, 4, 0xFFFFFFF8, 7, 5, 7, 11, 0, 0xFFFFFFFF),
        # Slab 2 middle word witness
        (0, 0xFFFFFFFF, 0, 0xFFFFFFFF, 0, 100, 3, 10, 50, 60),
        # Hi overflow boundary (0xFFFFFFFE..0xFFFFFFFF)
        (0, 0xFFFFFFFF, 0, 0xFFFFFFFF, 0xFFFFFFFE, 10, 0xFFFFFFFF, 5, 6, 9),
    ]
    for i in range(n_box):
        if i < len(box_edge):
            (hv[i], hm[i], lv[i], lm[i], h_a[i], l_a[i], h_b[i], l_b[i], a32[i], b32[i]) = box_edge[i]
        else:
            m64 = rng.getrandbits(64)
            v64 = rng.getrandbits(64) & (~m64 & 0xFFFFFFFFFFFFFFFF)
            a64_v = rng.getrandbits(64)
            span = rng.choice([0, 1, 16, (1 << 32) - 3, (1 << 32) + 5, 1 << 34])
            b64_v = min(0xFFFFFFFFFFFFFFFF, a64_v + span)
            lo_lo = rng.getrandbits(32)
            hi_lo = min(0xFFFFFFFF, lo_lo + rng.choice([0, 1, 3, 255, 65535]))
            hv[i], hm[i] = (v64 >> 32) & 0xFFFFFFFF, (m64 >> 32) & 0xFFFFFFFF
            lv[i], lm[i] = v64 & 0xFFFFFFFF, m64 & 0xFFFFFFFF
            h_a[i], l_a[i] = (a64_v >> 32) & 0xFFFFFFFF, a64_v & 0xFFFFFFFF
            h_b[i], l_b[i] = (b64_v >> 32) & 0xFFFFFFFF, b64_v & 0xFFFFFFFF
            a32[i], b32[i] = lo_lo, hi_lo

    ne_box_avx = (ctypes.c_uint8 * n_box)()
    ne_box_sca = (ctypes.c_uint8 * n_box)()
    avx.box64_32_nonempty_batch(hv, hm, lv, lm, h_a, l_a, h_b, l_b, a32, b32, ne_box_avx, n_box)
    sca.box64_32_nonempty_batch(hv, hm, lv, lm, h_a, l_a, h_b, l_b, a32, b32, ne_box_sca, n_box)
    for i in range(n_box):
        if ne_box_avx[i] != ne_box_sca[i]:
            mm_avx_sca += 1
        v64 = (hv[i] << 32) | lv[i]
        m64 = (hm[i] << 32) | lm[i]
        a64_v = (h_a[i] << 32) | l_a[i]
        b64_v = (h_b[i] << 32) | l_b[i]
        if bool(ne_box_avx[i]) != py_box64_32_nonempty(v64, m64, a64_v, b64_v, a32[i], b32[i]):
            mm_py += 1

    # --- 3. Full 5-domain reg5d_nonempty (30,003 states with signed crossing intervals!) ---
    r_val = (ctypes.c_uint64 * n_reg5d)()
    r_mask = (ctypes.c_uint64 * n_reg5d)()
    r_umin = (ctypes.c_uint64 * n_reg5d)()
    r_umax = (ctypes.c_uint64 * n_reg5d)()
    r_smin = (ctypes.c_int64 * n_reg5d)()
    r_smax = (ctypes.c_int64 * n_reg5d)()
    r_u32min = (ctypes.c_uint32 * n_reg5d)()
    r_u32max = (ctypes.c_uint32 * n_reg5d)()
    r_s32min = (ctypes.c_int32 * n_reg5d)()
    r_s32max = (ctypes.c_int32 * n_reg5d)()

    i64_min, i64_max = -(1 << 63), (1 << 63) - 1
    i32_min, i32_max = -(1 << 31), (1 << 31) - 1
    for i in range(n_reg5d):
        if i == 0:
            # Wrap-gap empty
            r_val[i], r_mask[i] = 0, 0xFFFFFFFFFFFFFFFF
            r_umin[i], r_umax[i] = 5, (1 << 32) + 2
            r_smin[i], r_smax[i] = i64_min, i64_max
            r_u32min[i], r_u32max[i] = 3, 4
            r_s32min[i], r_s32max[i] = i32_min, i32_max
        elif i == 1:
            # Z3-5 arXiv:2611.23584 dead-path witness
            r_val[i], r_mask[i] = 17179869185, 13835058072462032894
            r_umin[i], r_umax[i] = 4611686035607257087, 4611686035607257088
            r_smin[i], r_smax[i] = i64_min, i64_max
            r_u32min[i], r_u32max[i] = 0, 0xFFFFFFFF
            r_s32min[i], r_s32max[i] = i32_min, i32_max
        else:
            m64 = rng.getrandbits(64)
            v64 = rng.getrandbits(64) & (~m64 & 0xFFFFFFFFFFFFFFFF)
            u_a = rng.getrandbits(64)
            u_b = min(0xFFFFFFFFFFFFFFFF, u_a + rng.choice([0, 7, (1 << 32) + 4, 1 << 62]))
            s_a = rng.randint(i64_min, i64_max)
            s_b = rng.randint(s_a, i64_max) if rng.random() > 0.05 else s_a - 1
            u32_a = rng.getrandbits(32)
            u32_b = min(0xFFFFFFFF, u32_a + rng.choice([0, 3, 1024, 1 << 30]))
            s32_a = rng.randint(i32_min, i32_max)
            s32_b = rng.randint(s32_a, i32_max) if rng.random() > 0.05 else s32_a - 1
            r_val[i], r_mask[i] = v64, m64
            r_umin[i], r_umax[i] = u_a, u_b
            r_smin[i], r_smax[i] = s_a, s_b
            r_u32min[i], r_u32max[i] = u32_a, u32_b
            r_s32min[i], r_s32max[i] = s32_a, s32_b

    ne_5d_avx = (ctypes.c_uint8 * n_reg5d)()
    ne_5d_sca = (ctypes.c_uint8 * n_reg5d)()
    avx.reg5d_nonempty_batch(
        r_val,
        r_mask,
        r_umin,
        r_umax,
        r_smin,
        r_smax,
        r_u32min,
        r_u32max,
        r_s32min,
        r_s32max,
        ne_5d_avx,
        n_reg5d,
    )
    sca.reg5d_nonempty_batch(
        r_val,
        r_mask,
        r_umin,
        r_umax,
        r_smin,
        r_smax,
        r_u32min,
        r_u32max,
        r_s32min,
        r_s32max,
        ne_5d_sca,
        n_reg5d,
    )
    for i in range(n_reg5d):
        if ne_5d_avx[i] != ne_5d_sca[i]:
            mm_avx_sca += 1
        py_ne = py_reg5d_nonempty(
            r_val[i],
            r_mask[i],
            r_umin[i],
            r_umax[i],
            r_smin[i],
            r_smax[i],
            r_u32min[i],
            r_u32max[i],
            r_s32min[i],
            r_s32max[i],
        )
        if bool(ne_5d_avx[i]) != py_ne:
            mm_py += 1

    # --- 4. Certified 64-bit tnum_add (10,000 states) ---
    av64, am64 = (ctypes.c_uint64 * n_add64)(), (ctypes.c_uint64 * n_add64)()
    bv64, bm64 = (ctypes.c_uint64 * n_add64)(), (ctypes.c_uint64 * n_add64)()
    ov_avx, om_avx = (ctypes.c_uint64 * n_add64)(), (ctypes.c_uint64 * n_add64)()
    ov_sca, om_sca = (ctypes.c_uint64 * n_add64)(), (ctypes.c_uint64 * n_add64)()
    for i in range(n_add64):
        m1, m2 = rng.getrandbits(64), rng.getrandbits(64)
        av64[i], am64[i] = rng.getrandbits(64) & (~m1 & 0xFFFFFFFFFFFFFFFF), m1
        bv64[i], bm64[i] = rng.getrandbits(64) & (~m2 & 0xFFFFFFFFFFFFFFFF), m2
    avx.tnum_add64_batch(av64, am64, bv64, bm64, ov_avx, om_avx, n_add64)
    sca.tnum_add64_batch(av64, am64, bv64, bm64, ov_sca, om_sca, n_add64)
    for i in range(n_add64):
        if ov_avx[i] != ov_sca[i] or om_avx[i] != om_sca[i]:
            mm_avx_sca += 1
        pv, pm = py_tnum_add64(av64[i], am64[i], bv64[i], bm64[i])
        if ov_avx[i] != pv or om_avx[i] != pm:
            mm_py += 1

    # --- 5. Cross-engine parity vs Go CGO_ENABLED=0 CLI ---
    k_go = min(n_go_subset, n_step32, n_box, n_reg5d, n_add64)
    go_in = {
        "step32": [{"v": int(v32[i]), "m": int(m32[i]), "lo": int(lo32[i])} for i in range(k_go)],
        "box64_32": [
            {
                "v": (int(hv[i]) << 32) | int(lv[i]),
                "m": (int(hm[i]) << 32) | int(lm[i]),
                "a64": (int(h_a[i]) << 32) | int(l_a[i]),
                "b64": (int(h_b[i]) << 32) | int(l_b[i]),
                "a32": int(a32[i]),
                "b32": int(b32[i]),
            }
            for i in range(k_go)
        ],
        "reg5d": [
            {
                "val": int(r_val[i]),
                "mask": int(r_mask[i]),
                "umin": int(r_umin[i]),
                "umax": int(r_umax[i]),
                "smin": int(r_smin[i]),
                "smax": int(r_smax[i]),
                "u32_min": int(r_u32min[i]),
                "u32_max": int(r_u32max[i]),
                "s32_min": int(r_s32min[i]),
                "s32_max": int(r_s32max[i]),
            }
            for i in range(k_go)
        ],
        "tnum_add64": [
            {"av": int(av64[i]), "am": int(am64[i]), "bv": int(bv64[i]), "bm": int(bm64[i])}
            for i in range(k_go)
        ],
    }
    go_out = run_go_parity_check(go_in)
    for i in range(k_go):
        if go_out["step32_y"][i] != y_avx[i] or go_out["step32_ok"][i] != ok_avx[i]:
            mm_go += 1
        if go_out["box64_32_ne"][i] != ne_box_avx[i]:
            mm_go += 1
        if go_out["reg5d_ne"][i] != ne_5d_avx[i]:
            mm_go += 1
        if go_out["add_v"][i] != ov_avx[i] or go_out["add_m"][i] != om_avx[i]:
            mm_go += 1

    # --- 6. Live Z3 QF_BV(64/32) spot-check on edge cases + random sample ---
    half_z3 = n_z3_spot // 2
    for i in range(half_z3):
        if not z3_verify_tnum_step32_point(v32[i], m32[i], lo32[i], y_avx[i], bool(ok_avx[i])):
            mm_z3 += 1
    for i in range(half_z3):
        if not z3_verify_reg5d_nonempty_point(
            r_val[i],
            r_mask[i],
            r_umin[i],
            r_umax[i],
            r_smin[i],
            r_smax[i],
            r_u32min[i],
            r_u32max[i],
            r_s32min[i],
            r_s32max[i],
            bool(ne_5d_avx[i]),
        ):
            mm_z3 += 1

    return ParityReport(
        total_states_checked=n_step32 + n_box + n_reg5d + n_add64,
        tnum_step32_states=n_step32,
        box64_32_states=n_box,
        reg5d_states=n_reg5d,
        tnum_add64_states=n_add64,
        z3_spot_checks=n_z3_spot,
        go_parity_states=k_go * 4,
        mismatches_avx_vs_scalar=mm_avx_sca,
        mismatches_vs_python=mm_py,
        mismatches_vs_go=mm_go,
        mismatches_vs_z3=mm_z3,
    )


def benchmark_zmm16_vs_scalar(
    batch_size: int = 65_536,
    n_sweeps: int = 60,
    n_boot: int = 5_000,
    seed: int = 20261215,
) -> list[BootstrapSpeedupResult]:
    """Interleaved quiescent latency sweep: AVX-512 ZMM16 vs scalar DLL (n_boot = 5,000 95% CIs)."""
    avx = NativeKernelDLL(AVX512_DLL)
    sca = NativeKernelDLL(SCALAR_DLL)
    rng = random.Random(seed)

    # Prepare buffers for tnum_step32_batch, box64_32_nonempty_batch, and reg5d_nonempty_batch
    v32 = (ctypes.c_uint32 * batch_size)()
    m32 = (ctypes.c_uint32 * batch_size)()
    lo32 = (ctypes.c_uint32 * batch_size)()
    out_y = (ctypes.c_uint32 * batch_size)()
    out_ok = (ctypes.c_uint8 * batch_size)()

    hv = (ctypes.c_uint32 * batch_size)()
    hm = (ctypes.c_uint32 * batch_size)()
    lv = (ctypes.c_uint32 * batch_size)()
    lm = (ctypes.c_uint32 * batch_size)()
    h_a = (ctypes.c_uint32 * batch_size)()
    l_a = (ctypes.c_uint32 * batch_size)()
    h_b = (ctypes.c_uint32 * batch_size)()
    l_b = (ctypes.c_uint32 * batch_size)()
    a32 = (ctypes.c_uint32 * batch_size)()
    b32 = (ctypes.c_uint32 * batch_size)()
    out_ne = (ctypes.c_uint8 * batch_size)()

    r_val = (ctypes.c_uint64 * batch_size)()
    r_mask = (ctypes.c_uint64 * batch_size)()
    r_umin = (ctypes.c_uint64 * batch_size)()
    r_umax = (ctypes.c_uint64 * batch_size)()
    r_smin = (ctypes.c_int64 * batch_size)()
    r_smax = (ctypes.c_int64 * batch_size)()
    r_u32min = (ctypes.c_uint32 * batch_size)()
    r_u32max = (ctypes.c_uint32 * batch_size)()
    r_s32min = (ctypes.c_int32 * batch_size)()
    r_s32max = (ctypes.c_int32 * batch_size)()

    i64_min, i64_max = -(1 << 63), (1 << 63) - 1
    i32_min, i32_max = -(1 << 31), (1 << 31) - 1
    for i in range(batch_size):
        m = rng.getrandbits(32)
        v = rng.getrandbits(32) & (~m & 0xFFFFFFFF)
        v32[i], m32[i], lo32[i] = v, m, rng.getrandbits(32)

        m64 = rng.getrandbits(64)
        v64 = rng.getrandbits(64) & (~m64 & 0xFFFFFFFFFFFFFFFF)
        a64_v = rng.getrandbits(64)
        b64_v = min(0xFFFFFFFFFFFFFFFF, a64_v + (1 << 32) + 5)
        lo_lo = rng.getrandbits(32)
        hi_lo = min(0xFFFFFFFF, lo_lo + 64)
        hv[i], hm[i] = (v64 >> 32) & 0xFFFFFFFF, (m64 >> 32) & 0xFFFFFFFF
        lv[i], lm[i] = v64 & 0xFFFFFFFF, m64 & 0xFFFFFFFF
        h_a[i], l_a[i] = (a64_v >> 32) & 0xFFFFFFFF, a64_v & 0xFFFFFFFF
        h_b[i], l_b[i] = (b64_v >> 32) & 0xFFFFFFFF, b64_v & 0xFFFFFFFF
        a32[i], b32[i] = lo_lo, hi_lo

        r_val[i], r_mask[i] = v64, m64
        r_umin[i], r_umax[i] = a64_v, b64_v
        r_smin[i], r_smax[i] = i64_min, i64_max
        r_u32min[i], r_u32max[i] = lo_lo, hi_lo
        r_s32min[i], r_s32max[i] = i32_min, i32_max

    # Warmup
    for _ in range(10):
        avx.tnum_step32_batch(v32, m32, lo32, out_y, out_ok, batch_size)
        sca.tnum_step32_batch(v32, m32, lo32, out_y, out_ok, batch_size)
        avx.box64_32_nonempty_batch(hv, hm, lv, lm, h_a, l_a, h_b, l_b, a32, b32, out_ne, batch_size)
        sca.box64_32_nonempty_batch(hv, hm, lv, lm, h_a, l_a, h_b, l_b, a32, b32, out_ne, batch_size)
        avx.reg5d_nonempty_batch(
            r_val,
            r_mask,
            r_umin,
            r_umax,
            r_smin,
            r_smax,
            r_u32min,
            r_u32max,
            r_s32min,
            r_s32max,
            out_ne,
            batch_size,
        )
        sca.reg5d_nonempty_batch(
            r_val,
            r_mask,
            r_umin,
            r_umax,
            r_smin,
            r_smax,
            r_u32min,
            r_u32max,
            r_s32min,
            r_s32max,
            out_ne,
            batch_size,
        )

    def measure_interleaved(fn_sca: Any, fn_avx: Any) -> tuple[list[float], list[float]]:
        t_sca_list: list[float] = []
        t_avx_list: list[float] = []
        for s in range(n_sweeps):
            if s % 2 == 0:
                t0 = time.perf_counter()
                fn_sca()
                t1 = time.perf_counter()
                fn_avx()
                t2 = time.perf_counter()
                t_sca_list.append((t1 - t0) * 1e6)
                t_avx_list.append((t2 - t1) * 1e6)
            else:
                t0 = time.perf_counter()
                fn_avx()
                t1 = time.perf_counter()
                fn_sca()
                t2 = time.perf_counter()
                t_avx_list.append((t1 - t0) * 1e6)
                t_sca_list.append((t2 - t1) * 1e6)
        return t_sca_list, t_avx_list

    s_step, a_step = measure_interleaved(
        lambda: sca.tnum_step32_batch(v32, m32, lo32, out_y, out_ok, batch_size),
        lambda: avx.tnum_step32_batch(v32, m32, lo32, out_y, out_ok, batch_size),
    )
    s_box, a_box = measure_interleaved(
        lambda: sca.box64_32_nonempty_batch(hv, hm, lv, lm, h_a, l_a, h_b, l_b, a32, b32, out_ne, batch_size),
        lambda: avx.box64_32_nonempty_batch(hv, hm, lv, lm, h_a, l_a, h_b, l_b, a32, b32, out_ne, batch_size),
    )
    s_5d, a_5d = measure_interleaved(
        lambda: sca.reg5d_nonempty_batch(
            r_val,
            r_mask,
            r_umin,
            r_umax,
            r_smin,
            r_smax,
            r_u32min,
            r_u32max,
            r_s32min,
            r_s32max,
            out_ne,
            batch_size,
        ),
        lambda: avx.reg5d_nonempty_batch(
            r_val,
            r_mask,
            r_umin,
            r_umax,
            r_smin,
            r_smax,
            r_u32min,
            r_u32max,
            r_s32min,
            r_s32max,
            out_ne,
            batch_size,
        ),
    )

    return [
        paired_bootstrap_speedup(
            f"tnum_step32_batch[{batch_size}]", s_step, a_step, n_boot=n_boot, seed=seed
        ),
        paired_bootstrap_speedup(
            f"box64_32_nonempty_batch[{batch_size}]", s_box, a_box, n_boot=n_boot, seed=seed + 1
        ),
        paired_bootstrap_speedup(
            f"reg5d_nonempty_batch[{batch_size}]", s_5d, a_5d, n_boot=n_boot, seed=seed + 2
        ),
    ]
