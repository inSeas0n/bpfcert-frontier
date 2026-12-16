/-
  Negative Control 3 (CVE-2020-8835): Naive 64→32 interval truncation without
  hi32 equality guard fails for `lo = 0, hi = 2^32 + 1, x = 2^32 - 1`. MUST fail (rc = 1).
-/
import FiveDomainThreeSlab

open BPFCert.T2

theorem neg_t2_naive_64to32_truncation :
    ∀ lo hi x : Nat, lo ≤ x → x ≤ hi → lo % POW32 ≤ hi % POW32 → x % POW32 ≤ hi % POW32 := by
  intro lo hi x h1 h2 h3
  omega
