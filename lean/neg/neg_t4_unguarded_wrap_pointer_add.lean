/-
  Negative Control 9: Omitting the `no_wrap` guard allows 64-bit pointer wrap-around
  `(rBase + 14) % 2^64 ≤ dataEnd` while `rBase + 14 > dataEnd`. MUST fail (rc = 1).
-/
import EqSatAIAndCertTemplate

open BPFCert.T4

theorem neg_t4_unguarded_wrap_pointer_add :
    ∀ rBase dataEnd : Nat,
      (rBase + 14) % POW64 ≤ dataEnd → rBase + 14 ≤ dataEnd := by
  intro rBase dataEnd h
  omega
