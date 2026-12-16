/-
  Negative Control 6 (CVE-2022-23222): Claiming unrefined `PtrOrNull` is safe
  for pointer arithmetic MUST fail kernel elaboration (rc = 1).
-/
import TnumArithmeticAndCVEGates

open BPFCert.T3

theorem neg_t3_ptr_or_null_unguarded_add :
    RegTag.ptrOrNull.safeForPtrArith = true := by
  decide
