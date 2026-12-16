"""Sealed SHA-256 benchmark manifests, confusion matrix & paired bootstrap statistics (Wall H5).

Pure Python stdlib (0 external deps, 0 B GPU).
SPDX-License-Identifier: MIT
"""

from __future__ import annotations

import hashlib
import json
import math
import random
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any


def canonical_json_bytes(obj: Any) -> bytes:
    """Canonical deterministic JSON serialization matching Go/Python SHA-256 parity."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def sha256_canonical(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def seal_manifest(manifest_path: Path, cohort_name: str, items: list[dict[str, Any]]) -> dict[str, Any]:
    """Seal SHA-256 digests of every item + overall cohort hash BEFORE timing runs (Wall H5)."""
    per_item = [
        {
            "name": str(item.get("name", item.get("cve_id", f"item_{i}"))),
            "sha256": sha256_canonical(item),
        }
        for i, item in enumerate(items)
    ]
    manifest = {
        "cohort": cohort_name,
        "count": len(items),
        "cohort_sha256": sha256_canonical(items),
        "items": per_item,
    }
    manifest_path.parent.mkdir(parents=True, exist_ok=True)
    manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return manifest


def verify_manifest(manifest_path: Path, items: list[dict[str, Any]]) -> bool:
    """Verify live cohort items match their pre-sealed SHA-256 manifest bit-for-bit."""
    if not manifest_path.exists():
        return False
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    if manifest.get("count") != len(items):
        return False
    if manifest.get("cohort_sha256") != sha256_canonical(items):
        return False
    per_item = manifest.get("items", [])
    if len(per_item) != len(items):
        return False
    for entry, item in zip(per_item, items, strict=True):
        if entry.get("sha256") != sha256_canonical(item):
            return False
    return True


@dataclass(frozen=True)
class ConfusionMatrix:
    """Exact classification confusion matrix (positive = SAFE program, negative = UNSAFE/attack)."""

    tp: int  # SAFE correctly verified SAFE
    fp: int  # UNSAFE/attack falsely accepted as SAFE (security failure: MUST be 0!)
    tn: int  # UNSAFE/attack correctly caught/rejected
    fn: int  # SAFE falsely rejected

    @property
    def total(self) -> int:
        return self.tp + self.fp + self.tn + self.fn

    @property
    def attack_catch_rate(self) -> float:
        denom = self.tn + self.fp
        return self.tn / denom if denom > 0 else 1.0

    @property
    def false_negative_attack_rate(self) -> float:
        """Fraction of unsafe/malicious attacks missed (security FNR = FP / (TN + FP))."""
        denom = self.tn + self.fp
        return self.fp / denom if denom > 0 else 0.0

    @property
    def false_rejection_rate(self) -> float:
        """Fraction of safe programs falsely rejected (= FN / (TP + FN))."""
        denom = self.tp + self.fn
        return self.fn / denom if denom > 0 else 0.0

    @property
    def accuracy(self) -> float:
        return (self.tp + self.tn) / self.total if self.total > 0 else 1.0

    def to_dict(self) -> dict[str, Any]:
        return {
            "tp_safe_accepted": self.tp,
            "fp_attack_missed": self.fp,
            "tn_attack_caught": self.tn,
            "fn_safe_rejected": self.fn,
            "total": self.total,
            "attack_catch_rate": round(self.attack_catch_rate, 6),
            "attack_fnr_missed": round(self.false_negative_attack_rate, 6),
            "safe_false_rejection_rate": round(self.false_rejection_rate, 6),
            "accuracy": round(self.accuracy, 6),
        }


def percentile(values: list[float], q: float) -> float:
    """Linear-interpolated percentile q in [0, 100]."""
    if not values:
        return 0.0
    xs = sorted(values)
    if len(xs) == 1:
        return xs[0]
    pos = (q / 100.0) * (len(xs) - 1)
    lo = math.floor(pos)
    hi = math.ceil(pos)
    if lo == hi:
        return xs[lo]
    frac = pos - lo
    return xs[lo] * (1.0 - frac) + xs[hi] * frac


@dataclass(frozen=True)
class BootstrapSpeedupResult:
    kernel: str
    n_samples: int
    n_boot: int
    scalar_p50_us: float
    scalar_p95_us: float
    avx512_p50_us: float
    avx512_p95_us: float
    point_speedup: float
    ci95_low: float
    ci95_high: float

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def paired_bootstrap_speedup(
    kernel: str,
    scalar_us: list[float],
    avx512_us: list[float],
    n_boot: int = 5000,
    seed: int = 20261215,
) -> BootstrapSpeedupResult:
    """Compute paired bootstrap 95% CI for ratio of medians (scalar / avx512) with n_boot >= 5,000."""
    if len(scalar_us) != len(avx512_us) or len(scalar_us) == 0:
        raise ValueError("scalar_us and avx512_us must be non-empty equal-length lists")
    if n_boot < 1000:
        raise ValueError("n_boot must be >= 1000 (spec requires 5,000)")

    n = len(scalar_us)
    sca_p50 = percentile(scalar_us, 50.0)
    sca_p95 = percentile(scalar_us, 95.0)
    avx_p50 = percentile(avx512_us, 50.0)
    avx_p95 = percentile(avx512_us, 95.0)
    point = sca_p50 / avx_p50 if avx_p50 > 0.0 else float("inf")

    rng = random.Random(seed)
    boot_ratios: list[float] = []
    for _ in range(n_boot):
        idxs = [rng.randrange(n) for _ in range(n)]
        s_samp = sorted(scalar_us[k] for k in idxs)
        a_samp = sorted(avx512_us[k] for k in idxs)
        mid = n // 2
        if n % 2 == 1:
            sm = s_samp[mid]
            am = a_samp[mid]
        else:
            sm = 0.5 * (s_samp[mid - 1] + s_samp[mid])
            am = 0.5 * (a_samp[mid - 1] + a_samp[mid])
        boot_ratios.append(sm / am if am > 0.0 else float("inf"))

    ci_lo = percentile(boot_ratios, 2.5)
    ci_hi = percentile(boot_ratios, 97.5)
    return BootstrapSpeedupResult(
        kernel=kernel,
        n_samples=n,
        n_boot=n_boot,
        scalar_p50_us=round(sca_p50, 3),
        scalar_p95_us=round(sca_p95, 3),
        avx512_p50_us=round(avx_p50, 3),
        avx512_p95_us=round(avx_p95, 3),
        point_speedup=round(point, 3),
        ci95_low=round(ci_lo, 3),
        ci95_high=round(ci_hi, 3),
    )
