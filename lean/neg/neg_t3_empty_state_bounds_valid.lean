/-
  Negative Control 7 (CVE-2023-2163 / dead-path inversion): An inverted interval
  `[umin = 4, umax = 2]` cannot contain any concrete register value. MUST fail (rc = 1).
-/
import FiveDomainThreeSlab

open BPFCert.T2

theorem neg_t3_empty_state_bounds_valid :
    ∃ x : Nat, 4 ≤ x ∧ x ≤ 2 := by
  exact ⟨3, by omega, by omega⟩
