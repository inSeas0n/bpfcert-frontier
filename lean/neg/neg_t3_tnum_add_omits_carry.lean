/-
  Negative Control 5: Buggy `tnum_add` omitting carry propagation (`mu = a.mask ||| b.mask`)
  fails on `a = (0, 1), b = (1, 0), x = 1, y = 1`. MUST fail (rc = 1).
-/
import TnumGaloisAndStep

open BPFCert.T1

theorem neg_t3_tnum_add_omits_carry :
    let a : Tnum 8 := ⟨0#8, 1#8⟩
    let b : Tnum 8 := ⟨1#8, 0#8⟩
    let bugMu := a.mask ||| b.mask
    let bugRes : Tnum 8 := ⟨(a.val + b.val) &&& ~~~bugMu, bugMu⟩
    bugRes.Contains ((1#8) + (1#8)) := by
  unfold Tnum.Contains
  decide
