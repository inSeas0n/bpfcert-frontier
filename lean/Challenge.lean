import EqSatAIAndCertTemplate

/-!
# The Theorems of BPFCert, Restated, and Their Axioms (`Challenge.lean`)

`lake build` builds this file. Structured after the Palomar / minimal-import `Challenge.lean`
convention (Pure `Init`-only Lean 4.37.0, `0` external libraries):
- Each definitional `example` shows by `rfl` how every predicate and operator used by the main
  theorems unfolds into primitive Lean `Init` types (`Nat`, `Int`, `Bool`, `BitVec`, `Option`, `List`).
- Each theorem `example` restates all 28 curated headline theorems across the four core paper
  theorem families (`T1`–`T4`) with their full un-abbreviated types.
- Every `#guard_msgs` block fails the build unless every audited theorem matches its exact live
  axiom footprint strictly within `{propext, Classical.choice, Quot.sound}` (`4` zero-axiom,
  `1` `[propext, Classical.choice]`, `23` `[propext, Classical.choice, Quot.sound]`; `0` `sorryAx`,
  `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms).
-/

open BPFCert.T1
open BPFCert.T2
open BPFCert.T3
open BPFCert.T4

namespace BPFCert.Challenge

/-! ## Definitions (Definitional Unfolding Checks) -/

example {w : Nat} (t : Tnum w) :
    t.WellFormed = (t.val &&& t.mask = 0#w) := rfl

example {w : Nat} (t : Tnum w) (x : BitVec w) :
    t.Contains x = ((x &&& ~~~t.mask) = t.val) := rfl

example (w : Nat) : Tnum.top w = ⟨0#w, ~~~(0#w)⟩ := rfl
example {w : Nat} (x : BitVec w) : Tnum.const x = ⟨x, 0#w⟩ := rfl
example {w : Nat} (t : Tnum w) : t.minVal = t.val := rfl
example {w : Nat} (t : Tnum w) : t.maxVal = (t.val ||| t.mask) := rfl

example {w : Nat} (a b : Tnum w) :
    Tnum.meetOpt a b =
      let knownBoth := ~~~a.mask &&& ~~~b.mask
      if (a.val &&& knownBoth) = (b.val &&& knownBoth) then
        let m := a.mask &&& b.mask
        let v := (a.val ||| b.val) &&& ~~~m
        some ⟨v, m⟩
      else
        none := rfl

example {w : Nat} (a b : Tnum w) :
    Tnum.join a b =
      let m := a.mask ||| b.mask ||| (a.val ^^^ b.val)
      ⟨a.val &&& ~~~m, m⟩ := rfl

example {w : Nat} (a b : Tnum w) :
    Tnum.band a b =
      let alpha := a.val ||| a.mask
      let beta := b.val ||| b.mask
      let v := a.val &&& b.val
      ⟨v, alpha &&& beta &&& ~~~v⟩ := rfl

example {w : Nat} (a b : Tnum w) :
    Tnum.bor a b =
      let v := a.val ||| b.val
      ⟨v, (a.mask ||| b.mask) &&& ~~~v⟩ := rfl

example {w : Nat} (a b : Tnum w) :
    Tnum.bxor a b =
      let m := a.mask ||| b.mask
      ⟨(a.val ^^^ b.val) &&& ~~~m, m⟩ := rfl

example (k v m : Nat) :
    TnumNatWF k v m = (v < 2 ^ k ∧ m < 2 ^ k ∧ ∀ i, i < k → (v.testBit i && m.testBit i) = false) := rfl

example (k v m x : Nat) :
    MatchesTnum k v m x = (x < 2 ^ k ∧ ∀ i, i < k → m.testBit i = false → x.testBit i = v.testBit i) := rfl

example (v m lo : Nat) :
    tnumStepNat 0 v m lo = (if lo = 0 then some 0 else none) := rfl

example (k v m lo hi : Nat) :
    tnumNonEmpty k v m lo hi =
      match tnumStepNat k v m lo with
      | some y => decide (y ≤ hi)
      | none   => false := rfl

example : POW32 = 2 ^ 32 ∧ POW64 = 2 ^ 64 ∧ SIGN32 = 2 ^ 31 ∧ SIGN64 = 2 ^ 63 :=
  ⟨rfl, rfl, rfl, rfl⟩

example (w x : Nat) :
    toSigned w x = (if x < 2 ^ (w - 1) then (x : Int) else (x : Int) - (2 ^ w : Nat)) := rfl

example (w : Nat) (smin smax : Int) :
    splitSignedToUnsigned w smin smax =
      if smin > smax then
        []
      else if smin < 0 && smax ≥ 0 then
        [(0, smax.toNat), ((smin + (2 ^ w : Nat)).toNat, 2 ^ w - 1)]
      else if smax < 0 then
        [((smin + (2 ^ w : Nat)).toNat, (smax + (2 ^ w : Nat)).toNat)]
      else
        [(smin.toNat, smax.toNat)] := rfl

example (lo hi : Nat) (pieces : List (Nat × Nat)) :
    intersectIntervalList lo hi pieces =
      pieces.filterMap fun p =>
        if max lo p.1 ≤ min hi p.2 then some (max lo p.1, min hi p.2) else none := rfl

example (st : RegState5D) :
    st.WellFormed =
      (TnumNatWF 64 st.tnumVal st.tnumMask ∧
        st.umax < POW64 ∧
        st.u32Max < POW32 ∧
        -((SIGN64 : Nat) : Int) ≤ st.smin ∧ st.smax < ((SIGN64 : Nat) : Int) ∧
        -((SIGN32 : Nat) : Int) ≤ st.s32Min ∧ st.s32Max < ((SIGN32 : Nat) : Int)) := rfl

example (st : RegState5D) (x : Nat) :
    st.Contains x =
      (MatchesTnum 64 st.tnumVal st.tnumMask x ∧
        st.umin ≤ x ∧ x ≤ st.umax ∧
        st.smin ≤ toSigned 64 x ∧ toSigned 64 x ≤ st.smax ∧
        st.u32Min ≤ x % POW32 ∧ x % POW32 ≤ st.u32Max ∧
        st.s32Min ≤ toSigned 32 (x % POW32) ∧ toSigned 32 (x % POW32) ≤ st.s32Max) := rfl

example (st : RegState5D) :
    reg5DNonEmpty st =
      let u64Boxes := intersectIntervalList st.umin st.umax (splitSignedToUnsigned 64 st.smin st.smax)
      let u32Boxes := intersectIntervalList st.u32Min st.u32Max (splitSignedToUnsigned 32 st.s32Min st.s32Max)
      u64Boxes.any fun p =>
        u32Boxes.any fun q =>
          box64_32_nonEmpty st.tnumVal st.tnumMask p.1 p.2 q.1 q.2 := rfl

example {w : Nat} (a b : Tnum w) :
    tnumAdd a b =
      let sm    := a.mask + b.mask
      let sv    := a.val + b.val
      let sigma := sm + sv
      let chi   := sigma ^^^ sv
      let mu    := chi ||| a.mask ||| b.mask
      ⟨sv &&& ~~~mu, mu⟩ := rfl

example {w : Nat} (a : Tnum w) (s : Nat) :
    tnumLshift a s = ⟨a.val <<< s, a.mask <<< s⟩ := rfl

example {w : Nat} (a : Tnum w) (s : Nat) :
    tnumRshift a s = ⟨a.val >>> s, a.mask >>> s⟩ := rfl

example :
    RegTag.ptrValid.safeForPtrArith = true ∧
    RegTag.ptrOrNull.safeForPtrArith = false ∧
    RegTag.ptrOrNull.refineNonNull = RegTag.ptrValid :=
  ⟨rfl, rfl, rfl⟩

example (b : CertBlock) :
    b.isSafe = (decide (b.accessOff + b.accessSz ≤ b.maxOffset) && decide (1 ≤ b.divMin)) := rfl

/-! ## Theorem Family T1: Tristate Bitvector Galois Connection, Bitwise Transfers & Exact `tnum_step` -/

example {w : Nat} {t : Tnum w} {x : BitVec w}
    (hwf : t.WellFormed) (hc : t.Contains x) :
    t.minVal.toNat ≤ x.toNat ∧ x.toNat ≤ t.maxVal.toNat :=
  tnum_contains_bounds hwf hc

example {w : Nat} {a b c : Tnum w} {x : BitVec w}
    (ha : a.WellFormed) (hb : b.WellFormed)
    (hmeet : Tnum.meetOpt a b = some c) :
    c.WellFormed ∧ (c.Contains x ↔ a.Contains x ∧ b.Contains x) :=
  tnum_meet_sound ha hb hmeet

example {w : Nat} {a b : Tnum w} {x : BitVec w}
    (ha : a.WellFormed) (hb : b.WellFormed) :
    (Tnum.join a b).WellFormed ∧
    ((a.Contains x ∨ b.Contains x) → (Tnum.join a b).Contains x) :=
  tnum_join_sound ha hb

example {w : Nat} {a b : Tnum w} {x y : BitVec w}
    (ha : a.WellFormed) (hb : b.WellFormed)
    (hax : a.Contains x) (hby : b.Contains y) :
    (Tnum.band a b).WellFormed ∧ (Tnum.band a b).Contains (x &&& y) :=
  tnum_and_sound ha hb hax hby

example {w : Nat} {a b : Tnum w} {x y : BitVec w}
    (ha : a.WellFormed) (hb : b.WellFormed)
    (hax : a.Contains x) (hby : b.Contains y) :
    (Tnum.bor a b).WellFormed ∧ (Tnum.bor a b).Contains (x ||| y) :=
  tnum_or_sound ha hb hax hby

example {w : Nat} {a b : Tnum w} {x y : BitVec w}
    (ha : a.WellFormed) (hb : b.WellFormed)
    (hax : a.Contains x) (hby : b.Contains y) :
    (Tnum.bxor a b).WellFormed ∧ (Tnum.bxor a b).Contains (x ^^^ y) :=
  tnum_xor_sound ha hb hax hby

example (k v m lo : Nat) (hwf : TnumNatWF k v m) :
    (∀ y, tnumStepNat k v m lo = some y →
      lo ≤ y ∧ MatchesTnum k v m y ∧ ∀ z, lo ≤ z → z < y → ¬MatchesTnum k v m z) ∧
    (tnumStepNat k v m lo = none → ∀ z, lo ≤ z → ¬MatchesTnum k v m z) :=
  tnumStepNat_spec k v m lo hwf

example (k v m lo hi : Nat) (hwf : TnumNatWF k v m) :
    tnumNonEmpty k v m lo hi = true ↔
      ∃ x, lo ≤ x ∧ x ≤ hi ∧ MatchesTnum k v m x :=
  tnumNonEmpty_iff k v m lo hi hwf

/-! ## Theorem Family T2: Five-Domain Register State, Exact 3-Slab Emptiness & `hi32` Projection -/

example (w : Nat) (hw : 1 ≤ w) (smin smax : Int)
    (hsmin : -((2 ^ (w - 1) : Nat) : Int) ≤ smin)
    (hsmax : smax < ((2 ^ (w - 1) : Nat) : Int))
    (x : Nat) (hx : x < 2 ^ w) :
    (smin ≤ toSigned w x ∧ toSigned w x ≤ smax) ↔
      ∃ p ∈ splitSignedToUnsigned w smin smax, p.1 ≤ x ∧ x ≤ p.2 :=
  splitSignedToUnsigned_iff w hw smin smax hsmin hsmax x hx

example (v m x : Nat) (hx : x < POW64) :
    MatchesTnum 64 v m x ↔
      MatchesTnum 32 (v / POW32) (m / POW32) (x / POW32) ∧
      MatchesTnum 32 (v % POW32) (m % POW32) (x % POW32) :=
  matchesTnum64_iff_split32 v m x hx

example (v m A B a b : Nat)
    (hwf : TnumNatWF 64 v m) (hB64 : B < POW64) (hb32 : b < POW32) :
    box64_32_nonEmpty v m A B a b = true ↔
      ∃ x, MatchesTnum 64 v m x ∧ A ≤ x ∧ x ≤ B ∧ a ≤ x % POW32 ∧ x % POW32 ≤ b :=
  box64_32_nonEmpty_iff v m A B a b hwf hB64 hb32

example (st : RegState5D) (hwf : st.WellFormed) :
    reg5DNonEmpty st = true ↔ ∃ x, st.Contains x :=
  reg5DNonEmpty_iff st hwf

example (lo hi x : Nat)
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hsame : lo / POW32 = hi / POW32) :
    lo % POW32 ≤ x % POW32 ∧ x % POW32 ≤ hi % POW32 :=
  proj64to32_sound lo hi x hlo hhi hsame

example :
    ∀ x : Nat, ¬(5 ≤ x ∧ x ≤ POW32 + 2 ∧ 3 ≤ x % POW32 ∧ x % POW32 ≤ 4) :=
  wrap_gap_jointly_empty

/-! ## Theorem Family T3: Linux `tnum_add`/Shift Soundness & Historical eBPF CVE Guards -/

example {w : Nat} {a b : Tnum w} {x y : BitVec w}
    (ha : a.WellFormed) (hb : b.WellFormed)
    (hax : a.Contains x) (hby : b.Contains y) :
    (tnumAdd a b).WellFormed ∧ (tnumAdd a b).Contains (x + y) :=
  tnum_add_sound ha hb hax hby

example {w : Nat} {a : Tnum w} {x : BitVec w} (s : Nat)
    (ha : a.WellFormed) (hax : a.Contains x) :
    (tnumLshift a s).WellFormed ∧ (tnumLshift a s).Contains (x <<< s) :=
  tnum_lshift_sound s ha hax

example {w : Nat} {a : Tnum w} {x : BitVec w} (s : Nat)
    (ha : a.WellFormed) (hax : a.Contains x) :
    (tnumRshift a s).WellFormed ∧ (tnumRshift a s).Contains (x >>> s) :=
  tnum_rshift_sound s ha hax

example :
    RegTag.ptrOrNull.safeForPtrArith = false ∧
    RegTag.ptrOrNull.refineNonNull.safeForPtrArith = true :=
  cve_2022_23222_null_check_required

example {a b : Tnum 32} {x y : BitVec 32}
    (ha : a.WellFormed) (hb : b.WellFormed) (hax : a.Contains x) (hby : b.Contains y) :
    (Tnum.band a b).minVal.toNat ≤ (x &&& y).toNat ∧
    (x &&& y).toNat ≤ (Tnum.band a b).maxVal.toNat :=
  cve_2021_3490_alu32_and_bounds_sound ha hb hax hby

example (st : RegState5D)
    (hwf : st.WellFormed) (hne : reg5DNonEmpty st = true) :
    max st.umin st.tnumVal ≤ min st.umax (st.tnumVal + st.tnumMask) :=
  cve_2023_2163_sync_nonempty_no_inversion st hwf hne

example :
    let lo : Nat := 0
    let hi : Nat := POW32 + 1
    let c  : Nat := POW32 - 1
    lo ≤ c ∧ c ≤ hi ∧ lo % POW32 ≤ hi % POW32 ∧ ¬(c % POW32 ≤ hi % POW32) :=
  concrete_cve_2020_8835_witness

/-! ## Theorem Family T4: Flow-Sensitive `EqSat-AI`, Dead-Path Pruning & Zero-Axiom Cert Templates -/

example {rBase rHi delta dataEnd off sz : Nat}
    (hrel : RelOffsetFact rBase rHi delta)
    (hguard : rHi ≤ dataEnd)
    (hfit : off + sz ≤ delta) :
    rBase + off + sz ≤ dataEnd ∧ rBase + off + sz < POW64 :=
  eqsat_xdp_bounds_sound hrel hguard hfit

example {r1 r2 r3 d1 d2 : Nat}
    (h12 : RelOffsetFact r1 r2 d1) (h23 : RelOffsetFact r2 r3 d2) :
    RelOffsetFact r1 r3 (d1 + d2) :=
  eqsat_transitive_offset_sound h12 h23

example (st : RegState5D)
    (hwf : st.WellFormed) (hempty : reg5DNonEmpty st = false) :
    ∀ x : Nat, ¬st.Contains x :=
  dead_path_prune_sound st hwf hempty

example (idx k : Nat) :
    idx % 2 ^ k < 2 ^ k :=
  spectre_v1_mask_sound idx k

example (st : RegState5D) (hmin : 1 ≤ st.umin)
    {x : Nat} (hx : st.Contains x) : x ≠ 0 :=
  div_nonzero_guard_sound st hmin hx

example :
    ({ maxOffset := 34, accessOff := 30, accessSz := 4, divMin := 1 } : CertBlock).isSafe = true :=
  emitted_cert_xdp_eth_ip_safe

example :
    let rBase   : Nat := 1000
    let dataEnd : Nat := 1014
    rBase + 14 ≤ dataEnd ∧ ¬(rBase + 15 ≤ dataEnd) :=
  emitted_counterexample_xdp_15byte_oob

/-! ## Strict Exact Axiom Pinning (`⊆ {propext, Classical.choice, Quot.sound}`, `0 sorryAx`) -/

/-- info: 'BPFCert.T1.tnum_contains_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T1.tnum_contains_bounds

/-- info: 'BPFCert.T1.tnum_meet_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T1.tnum_meet_sound

/-- info: 'BPFCert.T1.tnum_join_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T1.tnum_join_sound

/-- info: 'BPFCert.T1.tnum_and_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T1.tnum_and_sound

/-- info: 'BPFCert.T1.tnum_or_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T1.tnum_or_sound

/-- info: 'BPFCert.T1.tnum_xor_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T1.tnum_xor_sound

/-- info: 'BPFCert.T1.tnumStepNat_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T1.tnumStepNat_spec

/-- info: 'BPFCert.T1.tnumNonEmpty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T1.tnumNonEmpty_iff

/-- info: 'BPFCert.T2.splitSignedToUnsigned_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T2.splitSignedToUnsigned_iff

/-- info: 'BPFCert.T2.matchesTnum64_iff_split32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T2.matchesTnum64_iff_split32

/-- info: 'BPFCert.T2.box64_32_nonEmpty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T2.box64_32_nonEmpty_iff

/-- info: 'BPFCert.T2.reg5DNonEmpty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T2.reg5DNonEmpty_iff

/-- info: 'BPFCert.T2.proj64to32_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T2.proj64to32_sound

/-- info: 'BPFCert.T2.wrap_gap_jointly_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T2.wrap_gap_jointly_empty

/-- info: 'BPFCert.T3.tnum_add_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T3.tnum_add_sound

/-- info: 'BPFCert.T3.tnum_lshift_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T3.tnum_lshift_sound

/-- info: 'BPFCert.T3.tnum_rshift_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T3.tnum_rshift_sound

/-- info: 'BPFCert.T3.cve_2022_23222_null_check_required' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T3.cve_2022_23222_null_check_required

/-- info: 'BPFCert.T3.cve_2021_3490_alu32_and_bounds_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T3.cve_2021_3490_alu32_and_bounds_sound

/-- info: 'BPFCert.T3.cve_2023_2163_sync_nonempty_no_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T3.cve_2023_2163_sync_nonempty_no_inversion

/-- info: 'BPFCert.T3.concrete_cve_2020_8835_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T3.concrete_cve_2020_8835_witness

/-- info: 'BPFCert.T4.eqsat_xdp_bounds_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T4.eqsat_xdp_bounds_sound

/-- info: 'BPFCert.T4.eqsat_transitive_offset_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T4.eqsat_transitive_offset_sound

/-- info: 'BPFCert.T4.dead_path_prune_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T4.dead_path_prune_sound

/-- info: 'BPFCert.T4.spectre_v1_mask_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T4.spectre_v1_mask_sound

/-- info: 'BPFCert.T4.div_nonzero_guard_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T4.div_nonzero_guard_sound

/-- info: 'BPFCert.T4.emitted_cert_xdp_eth_ip_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T4.emitted_cert_xdp_eth_ip_safe

/-- info: 'BPFCert.T4.emitted_counterexample_xdp_15byte_oob' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BPFCert.T4.emitted_counterexample_xdp_15byte_oob

end BPFCert.Challenge
