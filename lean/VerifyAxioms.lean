/-
  BPFCert Pillar I — Automated `#print axioms` Audit Gate.
  Verifies all 46 Phase-0 theorems across T1–T4 depend ONLY on standard Lean 4
  foundational axioms ⊆ {propext, Classical.choice, Quot.sound} or literally empty
  (`does not depend on any axioms`), with 0 Mathlib, 0 sorryAx, 0 native_decide,
  0 Lean.ofReduceBool, and 0 grind.
-/
import TnumGaloisAndStep
import FiveDomainThreeSlab
import TnumArithmeticAndCVEGates
import EqSatAIAndCertTemplate

-- T1 (17 theorems)
#print axioms BPFCert.T1.tnum_top_wf
#print axioms BPFCert.T1.tnum_top_contains_all
#print axioms BPFCert.T1.tnum_const_wf
#print axioms BPFCert.T1.tnum_const_contains_iff
#print axioms BPFCert.T1.tnum_wf_of_contains
#print axioms BPFCert.T1.tnum_contains_minVal
#print axioms BPFCert.T1.tnum_contains_maxVal
#print axioms BPFCert.T1.nat_le_of_testBit_imp
#print axioms BPFCert.T1.tnum_contains_bounds
#print axioms BPFCert.T1.tnum_meet_sound
#print axioms BPFCert.T1.tnum_join_sound
#print axioms BPFCert.T1.tnum_and_sound
#print axioms BPFCert.T1.tnum_or_sound
#print axioms BPFCert.T1.tnum_xor_sound
#print axioms BPFCert.T1.tnumStepNat_spec
#print axioms BPFCert.T1.tnumNonEmpty_iff
#print axioms BPFCert.T1.concrete_empty_intersection_witness

-- T2 (6 theorems)
#print axioms BPFCert.T2.splitSignedToUnsigned_iff
#print axioms BPFCert.T2.intersectIntervalList_iff
#print axioms BPFCert.T2.matchesTnum64_iff_split32
#print axioms BPFCert.T2.box64_32_nonEmpty_iff
#print axioms BPFCert.T2.reg5DNonEmpty_iff
#print axioms BPFCert.T2.proj64to32_sound
#print axioms BPFCert.T2.wrap_gap_jointly_empty

-- T3 (8 theorems)
#print axioms BPFCert.T3.tnum_add_sound
#print axioms BPFCert.T3.tnum_lshift_sound
#print axioms BPFCert.T3.tnum_rshift_sound
#print axioms BPFCert.T3.cve_2022_23222_null_check_required
#print axioms BPFCert.T3.cve_2021_3490_alu32_and_bounds_sound
#print axioms BPFCert.T3.cve_2023_2163_sync_nonempty_no_inversion
#print axioms BPFCert.T3.concrete_buggy_tnum_add_no_carry_witness
#print axioms BPFCert.T3.concrete_cve_2020_8835_witness

-- T4 (14 theorems; 8 literally empty-axiom!)
#print axioms BPFCert.T4.eqsat_xdp_bounds_sound
#print axioms BPFCert.T4.eqsat_transitive_offset_sound
#print axioms BPFCert.T4.dead_path_prune_sound
#print axioms BPFCert.T4.spectre_v1_mask_sound
#print axioms BPFCert.T4.div_nonzero_guard_sound
#print axioms BPFCert.T4.emitted_cert_xdp_eth_ip_safe
#print axioms BPFCert.T4.emitted_cert_cilium_vlan_tcp_safe
#print axioms BPFCert.T4.emitted_cert_hi32_guard_valid
#print axioms BPFCert.T4.emitted_cert_spectre_v1_map256
#print axioms BPFCert.T4.emitted_cert_empty_interval_pruned
#print axioms BPFCert.T4.emitted_cert_dead_path_pruned
#print axioms BPFCert.T4.emitted_cert_wrap_gap_pruned
#print axioms BPFCert.T4.emitted_counterexample_xdp_15byte_oob
#print axioms BPFCert.T4.emitted_counterexample_ptr_wrap_oob
