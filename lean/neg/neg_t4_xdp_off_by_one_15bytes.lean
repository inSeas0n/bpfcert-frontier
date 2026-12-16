/-
  Negative Control 8: Claiming a 15-byte read is safe inside a 14-byte verified
  Ethernet header (`CertBlock.isSafe`) MUST fail kernel elaboration (rc = 1).
-/
import EqSatAIAndCertTemplate

open BPFCert.T4

theorem neg_t4_xdp_off_by_one_15bytes :
    ({ maxOffset := 14, accessOff := 0, accessSz := 15, divMin := 1 } : CertBlock).isSafe = true := by
  decide
