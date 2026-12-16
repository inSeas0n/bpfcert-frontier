/-
  Negative Control 2: `tnum_step` / `tnumNonEmpty` rejects even interval `[2, 2]`
  against odd tnum `(val=1, mask=254)`. Claiming non-empty MUST fail (rc = 1).
-/
import TnumGaloisAndStep

open BPFCert.T1

theorem neg_t1_tnum_step_ignores_fixed_bit :
    tnumNonEmpty 8 1 254 2 2 = true := by
  decide
