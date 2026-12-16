/-
  Negative Control 4: Claiming the 64/32 wrap-gap box `u64 ∈ [5, 2^32 + 2]`,
  `u32 ∈ [3, 4]` is non-empty MUST fail kernel elaboration (rc = 1).
-/
import FiveDomainThreeSlab

open BPFCert.T2

theorem neg_t2_wrap_gap_claims_nonempty :
    box64_32_nonEmpty 0 (POW64 - 1) 5 (POW32 + 2) 3 4 = true := by
  decide
