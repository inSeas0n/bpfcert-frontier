/-
  Negative Control 1: An ill-formed tnum (val=3, mask=1, so val & mask = 1 ≠ 0)
  cannot contain 3. Kernel elaboration MUST fail (rc = 1).
-/
import TnumGaloisAndStep

open BPFCert.T1

theorem neg_t1_illformed_tnum_contains :
    (Tnum.mk (3#8) (1#8)).Contains (3#8) := by
  unfold Tnum.Contains
  decide
