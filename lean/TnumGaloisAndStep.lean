/-
  BPFCert Pillar I — Module T1: Tristate Bitvector (tnum) Galois Connection,
  Bitwise Transfer Soundness & Exact O(1) Abstract Step Function (arXiv:2611.23584).

  Pure Init-only Lean 4.37.0: 0 Mathlib, 0 sorryAx, 0 native_decide,
  0 Lean.ofReduceBool / bv_decide, 0 grind.
-/

namespace BPFCert.T1

/-- Arbitrary-width tristate bitvector: `val` holds known 1-bits, `mask` holds unknown bits. -/
structure Tnum (w : Nat) where
  val  : BitVec w
  mask : BitVec w
  deriving DecidableEq, Repr

/-- Tristate invariant: no bit may be simultaneously known-1 and unknown. -/
def Tnum.WellFormed {w : Nat} (t : Tnum w) : Prop :=
  t.val &&& t.mask = 0#w

/-- Concrete membership `x ∈ γ(t)`: every known bit of `x` matches `t.val`. -/
def Tnum.Contains {w : Nat} (t : Tnum w) (x : BitVec w) : Prop :=
  (x &&& ~~~t.mask) = t.val

def Tnum.top (w : Nat) : Tnum w :=
  ⟨0#w, ~~~(0#w)⟩

def Tnum.const {w : Nat} (x : BitVec w) : Tnum w :=
  ⟨x, 0#w⟩

def Tnum.minVal {w : Nat} (t : Tnum w) : BitVec w :=
  t.val

def Tnum.maxVal {w : Nat} (t : Tnum w) : BitVec w :=
  t.val ||| t.mask

def Tnum.meetOpt {w : Nat} (a b : Tnum w) : Option (Tnum w) :=
  let knownBoth := ~~~a.mask &&& ~~~b.mask
  if (a.val &&& knownBoth) = (b.val &&& knownBoth) then
    let m := a.mask &&& b.mask
    let v := (a.val ||| b.val) &&& ~~~m
    some ⟨v, m⟩
  else
    none

def Tnum.join {w : Nat} (a b : Tnum w) : Tnum w :=
  let m := a.mask ||| b.mask ||| (a.val ^^^ b.val)
  ⟨a.val &&& ~~~m, m⟩

def Tnum.band {w : Nat} (a b : Tnum w) : Tnum w :=
  let alpha := a.val ||| a.mask
  let beta  := b.val ||| b.mask
  let v     := a.val &&& b.val
  ⟨v, alpha &&& beta &&& ~~~v⟩

def Tnum.bor {w : Nat} (a b : Tnum w) : Tnum w :=
  let v := a.val ||| b.val
  ⟨v, (a.mask ||| b.mask) &&& ~~~v⟩

def Tnum.bxor {w : Nat} (a b : Tnum w) : Tnum w :=
  let m := a.mask ||| b.mask
  ⟨(a.val ^^^ b.val) &&& ~~~m, m⟩

theorem tnum_top_wf (w : Nat) : (Tnum.top w).WellFormed := by
  unfold Tnum.WellFormed Tnum.top
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp

theorem tnum_top_contains_all {w : Nat} (x : BitVec w) : (Tnum.top w).Contains x := by
  unfold Tnum.Contains Tnum.top
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp

theorem tnum_const_wf {w : Nat} (x : BitVec w) : (Tnum.const x).WellFormed := by
  unfold Tnum.WellFormed Tnum.const
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp

theorem tnum_const_contains_iff {w : Nat} (c x : BitVec w) :
    (Tnum.const c).Contains x ↔ x = c := by
  unfold Tnum.Contains Tnum.const
  constructor
  · intro h
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hi' := congrArg (fun bv : BitVec w => bv[i]) h
    simpa using hi'
  · intro h
    subst h
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp

theorem tnum_wf_of_contains {w : Nat} {t : Tnum w} {x : BitVec w}
    (h : t.Contains x) : t.WellFormed := by
  unfold Tnum.WellFormed
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hi' := congrArg (fun bv : BitVec w => bv[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at hi' ⊢
  rw [← hi']
  cases t.mask[i] <;> simp

theorem tnum_contains_minVal {w : Nat} {t : Tnum w} (hwf : t.WellFormed) :
    t.Contains t.minVal := by
  unfold Tnum.Contains Tnum.minVal
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have h0 := congrArg (fun bv : BitVec w => bv[i]) hwf
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at h0 ⊢
  cases hv : t.val[i] <;> cases hm : t.mask[i] <;> simp_all

theorem tnum_contains_maxVal {w : Nat} {t : Tnum w} (hwf : t.WellFormed) :
    t.Contains t.maxVal := by
  unfold Tnum.Contains Tnum.maxVal
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have h0 := congrArg (fun bv : BitVec w => bv[i]) hwf
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero] at h0 ⊢
  cases hv : t.val[i] <;> cases hm : t.mask[i] <;> simp_all

/-- Bitwise dominance implies unsigned integer order for all bit widths `n`. -/
theorem nat_le_of_testBit_imp :
    ∀ (n a b : Nat), a < 2 ^ n → b < 2 ^ n →
      (∀ i, a.testBit i = true → b.testBit i = true) → a ≤ b
  | 0, a, b, ha, hb, _ => by omega
  | n + 1, a, b, ha, hb, himp => by
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    have ha' : a / 2 < 2 ^ n := by omega
    have hb' : b / 2 < 2 ^ n := by omega
    have hdiv : a / 2 ≤ b / 2 := by
      apply nat_le_of_testBit_imp n (a / 2) (b / 2) ha' hb'
      intro i hi
      have h1 : a.testBit (i + 1) = true := by
        simpa [Nat.testBit_succ] using hi
      have h2 := himp (i + 1) h1
      simpa [Nat.testBit_succ] using h2
    have hmod : a % 2 ≤ b % 2 := by
      have h0 := himp 0
      cases hma : a % 2 with
      | zero => omega
      | succ r =>
        have hma1 : a % 2 = 1 := by omega
        have ht0 : a.testBit 0 = true := by
          simp [Nat.testBit_zero, hma1]
        have htb := h0 ht0
        have hmb1 : b % 2 = 1 := by
          simp [Nat.testBit_zero] at htb
          exact htb
        omega
    omega

theorem tnum_contains_bounds {w : Nat} {t : Tnum w} {x : BitVec w}
    (_hwf : t.WellFormed) (hc : t.Contains x) :
    t.minVal.toNat ≤ x.toNat ∧ x.toNat ≤ t.maxVal.toNat := by
  constructor
  · apply nat_le_of_testBit_imp w t.minVal.toNat x.toNat t.minVal.isLt x.isLt
    intro i hi
    by_cases hlt : i < w
    · have h1 : t.val[i] = true := by
        simpa [Tnum.minVal, BitVec.getElem_eq_testBit_toNat] using hi
      have h2 := congrArg (fun bv : BitVec w => bv[i]) hc
      simp only [BitVec.getElem_and, BitVec.getElem_not] at h2
      rw [← h2] at h1
      have hx : x[i] = true := by
        cases hxv : x[i] <;> simp_all
      simpa [BitVec.getElem_eq_testBit_toNat] using hx
    · have hzero : t.minVal.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le t.minVal.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hzero] at hi
      contradiction
  · apply nat_le_of_testBit_imp w x.toNat t.maxVal.toNat x.isLt t.maxVal.isLt
    intro i hi
    by_cases hlt : i < w
    · have hx : x[i] = true := by
        simpa [BitVec.getElem_eq_testBit_toNat] using hi
      have h2 := congrArg (fun bv : BitVec w => bv[i]) hc
      simp only [BitVec.getElem_and, BitVec.getElem_not] at h2
      have hm : (t.val ||| t.mask)[i] = true := by
        simp only [BitVec.getElem_or]
        cases hmv : t.mask[i] <;> simp_all
      simpa [Tnum.maxVal, BitVec.getElem_eq_testBit_toNat] using hm
    · have hzero : x.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hzero] at hi
      contradiction

private theorem bool_meet_left (bx av am bv bm : Bool)
    (hwa : (av && am) = false) (hwb : (bv && bm) = false)
    (hcompat : (av && (!am && !bm)) = (bv && (!am && !bm)))
    (hc : (bx && !(am && bm)) = ((av || bv) && !(am && bm))) :
    (bx && !am) = av := by
  revert bx av am bv bm hwa hwb hcompat hc; decide

private theorem bool_meet_right (bx av am bv bm : Bool)
    (hwa : (av && am) = false) (hwb : (bv && bm) = false)
    (hcompat : (av && (!am && !bm)) = (bv && (!am && !bm)))
    (hc : (bx && !(am && bm)) = ((av || bv) && !(am && bm))) :
    (bx && !bm) = bv := by
  revert bx av am bv bm hwa hwb hcompat hc; decide

private theorem bool_meet_intro (bx av am bv bm : Bool)
    (hwa : (av && am) = false) (hwb : (bv && bm) = false)
    (hax : (bx && !am) = av) (hbx : (bx && !bm) = bv) :
    (bx && !(am && bm)) = ((av || bv) && !(am && bm)) := by
  revert bx av am bv bm hwa hwb hax hbx; decide

theorem tnum_meet_sound {w : Nat} {a b c : Tnum w} {x : BitVec w}
    (ha : a.WellFormed) (hb : b.WellFormed)
    (hmeet : Tnum.meetOpt a b = some c) :
    c.WellFormed ∧ (c.Contains x ↔ a.Contains x ∧ b.Contains x) := by
  unfold Tnum.meetOpt at hmeet
  dsimp only at hmeet
  split at hmeet
  · rename_i hcompat
    injection hmeet with hc
    subst hc
    refine ⟨?_, ?_⟩
    · unfold Tnum.WellFormed
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_or, BitVec.getElem_zero]
      cases a.mask[i] <;> cases b.mask[i] <;> simp
    · constructor
      · intro hcx
        constructor
        · unfold Tnum.Contains
          apply BitVec.eq_of_getElem_eq
          intro i hi
          have h1 := congrArg (fun bv : BitVec w => bv[i]) hcx
          have h2 := congrArg (fun bv : BitVec w => bv[i]) hcompat
          have hwa := congrArg (fun bv : BitVec w => bv[i]) ha
          have hwb := congrArg (fun bv : BitVec w => bv[i]) hb
          simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero] at h1 h2 hwa hwb ⊢
          exact bool_meet_left x[i] a.val[i] a.mask[i] b.val[i] b.mask[i] hwa hwb h2 h1
        · unfold Tnum.Contains
          apply BitVec.eq_of_getElem_eq
          intro i hi
          have h1 := congrArg (fun bv : BitVec w => bv[i]) hcx
          have h2 := congrArg (fun bv : BitVec w => bv[i]) hcompat
          have hwa := congrArg (fun bv : BitVec w => bv[i]) ha
          have hwb := congrArg (fun bv : BitVec w => bv[i]) hb
          simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero] at h1 h2 hwa hwb ⊢
          exact bool_meet_right x[i] a.val[i] a.mask[i] b.val[i] b.mask[i] hwa hwb h2 h1
      · rintro ⟨hax, hbx⟩
        unfold Tnum.Contains
        apply BitVec.eq_of_getElem_eq
        intro i hi
        have h1 := congrArg (fun bv : BitVec w => bv[i]) hax
        have h2 := congrArg (fun bv : BitVec w => bv[i]) hbx
        have hwa := congrArg (fun bv : BitVec w => bv[i]) ha
        have hwb := congrArg (fun bv : BitVec w => bv[i]) hb
        simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero] at h1 h2 hwa hwb ⊢
        exact bool_meet_intro x[i] a.val[i] a.mask[i] b.val[i] b.mask[i] hwa hwb h1 h2
  · contradiction

private theorem bool_join_left (bx av am bv bm : Bool)
    (hwa : (av && am) = false) (hwb : (bv && bm) = false) (hx : (bx && !am) = av) :
    (bx && !(am || bm || (av ^^ bv))) = (av && !(am || bm || (av ^^ bv))) := by
  revert bx av am bv bm hwa hwb hx; decide

private theorem bool_join_right (bx av am bv bm : Bool)
    (hwa : (av && am) = false) (hwb : (bv && bm) = false) (hx : (bx && !bm) = bv) :
    (bx && !(am || bm || (av ^^ bv))) = (av && !(am || bm || (av ^^ bv))) := by
  revert bx av am bv bm hwa hwb hx; decide

theorem tnum_join_sound {w : Nat} {a b : Tnum w} {x : BitVec w}
    (ha : a.WellFormed) (hb : b.WellFormed) :
    (Tnum.join a b).WellFormed ∧
    ((a.Contains x ∨ b.Contains x) → (Tnum.join a b).Contains x) := by
  refine ⟨?_, ?_⟩
  · unfold Tnum.WellFormed Tnum.join
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_not, BitVec.getElem_zero]
    cases a.val[i] <;> cases a.mask[i] <;> cases b.val[i] <;> cases b.mask[i] <;> simp
  · intro h
    unfold Tnum.Contains Tnum.join
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hwa := congrArg (fun bv : BitVec w => bv[i]) ha
    have hwb := congrArg (fun bv : BitVec w => bv[i]) hb
    rcases h with hax | hbx
    · have hx := congrArg (fun bv : BitVec w => bv[i]) hax
      simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_not, BitVec.getElem_zero] at hwa hwb hx ⊢
      exact bool_join_left x[i] a.val[i] a.mask[i] b.val[i] b.mask[i] hwa hwb hx
    · have hx := congrArg (fun bv : BitVec w => bv[i]) hbx
      simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_not, BitVec.getElem_zero] at hwa hwb hx ⊢
      exact bool_join_right x[i] a.val[i] a.mask[i] b.val[i] b.mask[i] hwa hwb hx

private theorem bool_band_sound (bx by_ av am bv bm : Bool)
    (hwa : (av && am) = false) (hwb : (bv && bm) = false)
    (hx : (bx && !am) = av) (hy : (by_ && !bm) = bv) :
    ((bx && by_) && !((av || am) && (bv || bm) && !(av && bv))) = (av && bv) := by
  revert bx by_ av am bv bm hwa hwb hx hy; decide

theorem tnum_and_sound {w : Nat} {a b : Tnum w} {x y : BitVec w}
    (ha : a.WellFormed) (hb : b.WellFormed)
    (hax : a.Contains x) (hby : b.Contains y) :
    (Tnum.band a b).WellFormed ∧ (Tnum.band a b).Contains (x &&& y) := by
  refine ⟨?_, ?_⟩
  · unfold Tnum.WellFormed Tnum.band
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero]
    cases a.val[i] <;> cases b.val[i] <;> simp
  · unfold Tnum.Contains Tnum.band
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hwa := congrArg (fun bv : BitVec w => bv[i]) ha
    have hwb := congrArg (fun bv : BitVec w => bv[i]) hb
    have hx := congrArg (fun bv : BitVec w => bv[i]) hax
    have hy := congrArg (fun bv : BitVec w => bv[i]) hby
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero] at hwa hwb hx hy ⊢
    exact bool_band_sound x[i] y[i] a.val[i] a.mask[i] b.val[i] b.mask[i] hwa hwb hx hy

private theorem bool_bor_sound (bx by_ av am bv bm : Bool)
    (hwa : (av && am) = false) (hwb : (bv && bm) = false)
    (hx : (bx && !am) = av) (hy : (by_ && !bm) = bv) :
    ((bx || by_) && !((am || bm) && !(av || bv))) = (av || bv) := by
  revert bx by_ av am bv bm hwa hwb hx hy; decide

theorem tnum_or_sound {w : Nat} {a b : Tnum w} {x y : BitVec w}
    (ha : a.WellFormed) (hb : b.WellFormed)
    (hax : a.Contains x) (hby : b.Contains y) :
    (Tnum.bor a b).WellFormed ∧ (Tnum.bor a b).Contains (x ||| y) := by
  refine ⟨?_, ?_⟩
  · unfold Tnum.WellFormed Tnum.bor
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero]
    cases a.val[i] <;> cases b.val[i] <;> simp
  · unfold Tnum.Contains Tnum.bor
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hwa := congrArg (fun bv : BitVec w => bv[i]) ha
    have hwb := congrArg (fun bv : BitVec w => bv[i]) hb
    have hx := congrArg (fun bv : BitVec w => bv[i]) hax
    have hy := congrArg (fun bv : BitVec w => bv[i]) hby
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero] at hwa hwb hx hy ⊢
    exact bool_bor_sound x[i] y[i] a.val[i] a.mask[i] b.val[i] b.mask[i] hwa hwb hx hy

private theorem bool_bxor_sound (bx by_ av am bv bm : Bool)
    (hwa : (av && am) = false) (hwb : (bv && bm) = false)
    (hx : (bx && !am) = av) (hy : (by_ && !bm) = bv) :
    ((bx ^^ by_) && !(am || bm)) = ((av ^^ bv) && !(am || bm)) := by
  revert bx by_ av am bv bm hwa hwb hx hy; decide

theorem tnum_xor_sound {w : Nat} {a b : Tnum w} {x y : BitVec w}
    (ha : a.WellFormed) (hb : b.WellFormed)
    (hax : a.Contains x) (hby : b.Contains y) :
    (Tnum.bxor a b).WellFormed ∧ (Tnum.bxor a b).Contains (x ^^^ y) := by
  refine ⟨?_, ?_⟩
  · unfold Tnum.WellFormed Tnum.bxor
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_not, BitVec.getElem_zero]
    cases a.mask[i] <;> cases b.mask[i] <;> simp
  · unfold Tnum.Contains Tnum.bxor
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hwa := congrArg (fun bv : BitVec w => bv[i]) ha
    have hwb := congrArg (fun bv : BitVec w => bv[i]) hb
    have hx := congrArg (fun bv : BitVec w => bv[i]) hax
    have hy := congrArg (fun bv : BitVec w => bv[i]) hby
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_not, BitVec.getElem_zero] at hwa hwb hx hy ⊢
    exact bool_bxor_sound x[i] y[i] a.val[i] a.mask[i] b.val[i] b.mask[i] hwa hwb hx hy

/-! ### Exact `k`-Bit Tristate Membership & `tnumStepNat` Soundness + Completeness -/

/-- `k`-bit tristate well-formedness on natural numbers `< 2^k`. -/
def TnumNatWF (k v m : Nat) : Prop :=
  v < 2 ^ k ∧ m < 2 ^ k ∧ ∀ i, i < k → (v.testBit i && m.testBit i) = false

/-- `k`-bit tristate concretization: `x < 2^k` and every fixed bit `i < k` (`m[i] = false`) matches `v[i]`. -/
def MatchesTnum (k v m x : Nat) : Prop :=
  x < 2 ^ k ∧ ∀ i, i < k → m.testBit i = false → x.testBit i = v.testBit i

private theorem testBit_mod_pow2 (x k i : Nat) (hi : i < k) :
    (x % 2 ^ k).testBit i = x.testBit i := by
  rw [Nat.testBit_mod_two_pow]
  simp [hi]

private theorem testBit_add_pow2_self (r k : Nat) (hr : r < 2 ^ k) :
    (2 ^ k + r).testBit k = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hd : (2 ^ k + r) / 2 ^ k = 1 := by
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    rw [Nat.add_div_left r hpos]
    have h0 : r / 2 ^ k = 0 := Nat.div_eq_of_lt hr
    omega
  rw [hd]
  decide

private theorem testBit_lt_pow2_self (r k : Nat) (hr : r < 2 ^ k) :
    r.testBit k = false :=
  Nat.testBit_lt_two_pow hr

private theorem eq_add_mod_of_ge_lt (p z : Nat) (hge : p ≤ z) (hlt : z < 2 * p) :
    z = p + z % p := by
  have h1 : z % p = z - p := by
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Canonical MSB-downward exact `tnum_step` over `k` bits: returns the smallest
    `y ∈ [lo, 2^k - 1]` satisfying `MatchesTnum k v m y`, or `none` if none exists. -/
def tnumStepNat : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, lo => if lo = 0 then some 0 else none
  | k + 1, v, m, lo =>
    let bit := 2 ^ k
    if 2 * bit ≤ lo then
      none
    else
      let v'  := v % bit
      let m'  := m % bit
      let lo' := lo % bit
      if m.testBit k then
        if lo < bit then
          match tnumStepNat k v' m' lo' with
          | some y' => some y'
          | none    => some (bit + v')
        else
          (tnumStepNat k v' m' lo').map (bit + ·)
      else if v.testBit k then
        if lo < bit then
          some (bit + v')
        else
          (tnumStepNat k v' m' lo').map (bit + ·)
      else
        if lo < bit then
          tnumStepNat k v' m' lo'
        else
          none

theorem matchesTnum_self_val (k v m : Nat) (hwf : TnumNatWF k v m) :
    MatchesTnum k v m v :=
  ⟨hwf.1, fun _ _ _ => rfl⟩

/-- Exact soundness, minimality, and completeness of `tnumStepNat` for ALL bit widths `k`. -/
theorem tnumStepNat_spec :
    ∀ (k v m lo : Nat), TnumNatWF k v m →
      (∀ y, tnumStepNat k v m lo = some y →
        lo ≤ y ∧ MatchesTnum k v m y ∧ ∀ z, lo ≤ z → z < y → ¬MatchesTnum k v m z) ∧
      (tnumStepNat k v m lo = none → ∀ z, lo ≤ z → ¬MatchesTnum k v m z)
  | 0, _, _, lo, _ => by
    unfold tnumStepNat
    split
    · rename_i hlo
      subst hlo
      refine ⟨?_, ?_⟩
      · intro y hy
        injection hy with hy'
        subst hy'
        exact ⟨Nat.le_refl 0, ⟨by decide, fun i hi => by omega⟩, fun z _ hz => by omega⟩
      · intro h; contradiction
    · refine ⟨fun _ h => by contradiction, ?_⟩
      intro _ z _ hmatch
      have := hmatch.1
      omega
  | k + 1, v, m, lo, hwf => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hwf' : TnumNatWF k (v % 2 ^ k) (m % 2 ^ k) := by
      refine ⟨Nat.mod_lt _ hpos, Nat.mod_lt _ hpos, fun i hi => ?_⟩
      rw [testBit_mod_pow2 v k i hi, testBit_mod_pow2 m k i hi]
      exact hwf.2.2 i (by omega)
    have hsplit : ∀ x, x < 2 ^ (k + 1) →
        (MatchesTnum (k + 1) v m x ↔
          ((m.testBit k = false → x.testBit k = v.testBit k) ∧
            MatchesTnum k (v % 2 ^ k) (m % 2 ^ k) (x % 2 ^ k))) := by
      intro x hx
      constructor
      · intro hm
        refine ⟨fun hmk => hm.2 k (by omega) hmk, Nat.mod_lt _ hpos, fun i hi hmi => ?_⟩
        rw [testBit_mod_pow2 m k i hi] at hmi
        rw [testBit_mod_pow2 x k i hi, testBit_mod_pow2 v k i hi]
        exact hm.2 i (by omega) hmi
      · rintro ⟨hk, hlow⟩
        refine ⟨hx, fun i hi hmi => ?_⟩
        by_cases hik : i < k
        · have hmi' : (m % 2 ^ k).testBit i = false := by
            rw [testBit_mod_pow2 m k i hik]; exact hmi
          have hlow' := hlow.2 i hik hmi'
          rwa [testBit_mod_pow2 x k i hik, testBit_mod_pow2 v k i hik] at hlow'
        · have heq : i = k := by omega
          subst heq
          exact hk hmi
    have ih_lo := tnumStepNat_spec k (v % 2 ^ k) (m % 2 ^ k) (lo % 2 ^ k) hwf'
    have hhi_v' : ∀ (_hv_ok : m.testBit k = true ∨ v.testBit k = true),
        MatchesTnum (k + 1) v m (2 ^ k + v % 2 ^ k) := by
      intro hv_ok
      have hlt : 2 ^ k + v % 2 ^ k < 2 ^ (k + 1) := by
        have := Nat.mod_lt v hpos; omega
      rw [hsplit _ hlt]
      refine ⟨?_, ?_⟩
      · intro hmk
        have hvk : v.testBit k = true := by
          rcases hv_ok with hm1 | hv1
          · rw [hm1] at hmk; contradiction
          · exact hv1
        rw [testBit_add_pow2_self _ k (Nat.mod_lt v hpos), hvk]
      · have hmod : (2 ^ k + v % 2 ^ k) % 2 ^ k = v % 2 ^ k := by
          rw [Nat.add_mod_left, Nat.mod_mod]
        rw [hmod]
        exact matchesTnum_self_val k (v % 2 ^ k) (m % 2 ^ k) hwf'
    unfold tnumStepNat
    dsimp only
    split
    · rename_i hge
      refine ⟨fun _ h => by contradiction, fun _ z _ hm => ?_⟩
      have := hm.1; omega
    · rename_i hlt_lo
      split
      · rename_i hmk
        split
        · rename_i hlo_low
          have hlo_mod : lo % 2 ^ k = lo := Nat.mod_eq_of_lt hlo_low
          cases hrec : tnumStepNat k (v % 2 ^ k) (m % 2 ^ k) (lo % 2 ^ k) with
          | some y' =>
            refine ⟨?_, fun h => by contradiction⟩
            intro y hy
            injection hy with hy'; subst hy'
            have ⟨hge', hmy', hmin'⟩ := ih_lo.1 y' hrec
            have hy_lt : y' < 2 ^ (k + 1) := by have := hmy'.1; omega
            have hy_mod : y' % 2 ^ k = y' := Nat.mod_eq_of_lt hmy'.1
            refine ⟨by omega, ?_, ?_⟩
            · rw [hsplit y' hy_lt]
              exact ⟨fun h => by rw [hmk] at h; contradiction, by rwa [hy_mod]⟩
            · intro z hzl hzy hmz
              have hz_low : z < 2 ^ k := by have := hmy'.1; omega
              have hzm := (hsplit z hmz.1).mp hmz
              have hz_mod : z % 2 ^ k = z := Nat.mod_eq_of_lt hz_low
              rw [hz_mod] at hzm
              exact hmin' z (by omega) hzy hzm.2
          | none =>
            refine ⟨?_, fun h => by contradiction⟩
            intro y hy
            injection hy with hy'; subst hy'
            refine ⟨by omega, hhi_v' (Or.inl hmk), ?_⟩
            intro z hzl hzy hmz
            by_cases hz_low : z < 2 ^ k
            · have hzm := (hsplit z hmz.1).mp hmz
              have hz_mod : z % 2 ^ k = z := Nat.mod_eq_of_lt hz_low
              rw [hz_mod] at hzm
              exact ih_lo.2 hrec z (by omega) hzm.2
            · have hzm := (hsplit z hmz.1).mp hmz
              have hv_le : v % 2 ^ k ≤ z % 2 ^ k := by
                apply nat_le_of_testBit_imp k (v % 2 ^ k) (z % 2 ^ k) (Nat.mod_lt v hpos) (Nat.mod_lt z hpos)
                intro i hi
                by_cases hlti : i < k
                · cases hmi : (m % 2 ^ k).testBit i
                  · rw [hzm.2.2 i hlti hmi]; exact hi
                  · have hbad := hwf'.2.2 i hlti
                    rw [hi, hmi] at hbad; contradiction
                · have hz0 : (v % 2 ^ k).testBit i = false :=
                    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt v hpos) (Nat.pow_le_pow_right (by decide) (by omega)))
                  rw [hz0] at hi; contradiction
              have hzq : z = 2 ^ k + z % 2 ^ k :=
                eq_add_mod_of_ge_lt (2 ^ k) z (by omega) (by have := hmz.1; omega)
              omega
        · rename_i hlo_hi
          have hlo_eq : lo = 2 ^ k + lo % 2 ^ k :=
            eq_add_mod_of_ge_lt (2 ^ k) lo (by omega) (by omega)
          cases hrec : tnumStepNat k (v % 2 ^ k) (m % 2 ^ k) (lo % 2 ^ k) with
          | some y' =>
            simp only [Option.map_some]
            refine ⟨?_, fun h => by contradiction⟩
            intro y hy
            injection hy with hy'; subst hy'
            have ⟨hge', hmy', hmin'⟩ := ih_lo.1 y' hrec
            have hy_lt : 2 ^ k + y' < 2 ^ (k + 1) := by have := hmy'.1; omega
            refine ⟨by omega, ?_, ?_⟩
            · rw [hsplit _ hy_lt]
              have hmod : (2 ^ k + y') % 2 ^ k = y' := by
                rw [Nat.add_mod_left, Nat.mod_eq_of_lt hmy'.1]
              exact ⟨fun h => by rw [hmk] at h; contradiction, by rwa [hmod]⟩
            · intro z hzl hzy hmz
              have hzm := (hsplit z hmz.1).mp hmz
              have hzq : z = 2 ^ k + z % 2 ^ k :=
                eq_add_mod_of_ge_lt (2 ^ k) z (by omega) (by have := hmz.1; omega)
              exact hmin' (z % 2 ^ k) (by omega) (by omega) hzm.2
          | none =>
            simp only [Option.map_none]
            refine ⟨fun _ h => by contradiction, ?_⟩
            intro _ z hzl hmz
            have hzm := (hsplit z hmz.1).mp hmz
            have hzq : z = 2 ^ k + z % 2 ^ k :=
              eq_add_mod_of_ge_lt (2 ^ k) z (by omega) (by have := hmz.1; omega)
            exact ih_lo.2 hrec (z % 2 ^ k) (by omega) hzm.2
      · rename_i hmk_not
        have hmk : m.testBit k = false := Bool.eq_false_iff.mpr hmk_not
        split
        · rename_i hvk
          split
          · rename_i hlo_low
            refine ⟨?_, fun h => by contradiction⟩
            intro y hy
            injection hy with hy'; subst hy'
            refine ⟨by omega, hhi_v' (Or.inr hvk), ?_⟩
            intro z _ hzy hmz
            have hzm := (hsplit z hmz.1).mp hmz
            have hzk : z.testBit k = true := by rw [hzm.1 hmk, hvk]
            have hz_ge : 2 ^ k ≤ z := by
              by_cases hltz : z < 2 ^ k
              · have hzf := testBit_lt_pow2_self z k hltz
                rw [hzf] at hzk; contradiction
              · omega
            have hv_le : v % 2 ^ k ≤ z % 2 ^ k := by
              apply nat_le_of_testBit_imp k (v % 2 ^ k) (z % 2 ^ k) (Nat.mod_lt v hpos) (Nat.mod_lt z hpos)
              intro i hi
              by_cases hlti : i < k
              · cases hmi : (m % 2 ^ k).testBit i
                · rw [hzm.2.2 i hlti hmi]; exact hi
                · have hbad := hwf'.2.2 i hlti
                  rw [hi, hmi] at hbad; contradiction
              · have hz0 : (v % 2 ^ k).testBit i = false :=
                  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt v hpos) (Nat.pow_le_pow_right (by decide) (by omega)))
                rw [hz0] at hi; contradiction
            have hzq : z = 2 ^ k + z % 2 ^ k :=
              eq_add_mod_of_ge_lt (2 ^ k) z hz_ge (by have := hmz.1; omega)
            omega
          · rename_i hlo_hi
            have hlo_eq : lo = 2 ^ k + lo % 2 ^ k :=
              eq_add_mod_of_ge_lt (2 ^ k) lo (by omega) (by omega)
            cases hrec : tnumStepNat k (v % 2 ^ k) (m % 2 ^ k) (lo % 2 ^ k) with
            | some y' =>
              simp only [Option.map_some]
              refine ⟨?_, fun h => by contradiction⟩
              intro y hy
              injection hy with hy'; subst hy'
              have ⟨hge', hmy', hmin'⟩ := ih_lo.1 y' hrec
              have hy_lt : 2 ^ k + y' < 2 ^ (k + 1) := by have := hmy'.1; omega
              refine ⟨by omega, ?_, ?_⟩
              · rw [hsplit _ hy_lt]
                have hmod : (2 ^ k + y') % 2 ^ k = y' := by
                  rw [Nat.add_mod_left, Nat.mod_eq_of_lt hmy'.1]
                refine ⟨fun _ => ?_, by rwa [hmod]⟩
                rw [testBit_add_pow2_self y' k hmy'.1, hvk]
              · intro z hzl hzy hmz
                have hzm := (hsplit z hmz.1).mp hmz
                have hzq : z = 2 ^ k + z % 2 ^ k :=
                  eq_add_mod_of_ge_lt (2 ^ k) z (by omega) (by have := hmz.1; omega)
                exact hmin' (z % 2 ^ k) (by omega) (by omega) hzm.2
            | none =>
              simp only [Option.map_none]
              refine ⟨fun _ h => by contradiction, ?_⟩
              intro _ z hzl hmz
              have hzm := (hsplit z hmz.1).mp hmz
              have hzq : z = 2 ^ k + z % 2 ^ k :=
                eq_add_mod_of_ge_lt (2 ^ k) z (by omega) (by have := hmz.1; omega)
              exact ih_lo.2 hrec (z % 2 ^ k) (by omega) hzm.2
        · rename_i hvk_not
          have hvk : v.testBit k = false := Bool.eq_false_iff.mpr hvk_not
          split
          · rename_i hlo_low
            have hlo_mod : lo % 2 ^ k = lo := Nat.mod_eq_of_lt hlo_low
            cases hrec : tnumStepNat k (v % 2 ^ k) (m % 2 ^ k) (lo % 2 ^ k) with
            | some y' =>
              refine ⟨?_, fun h => by contradiction⟩
              intro y hy
              injection hy with hy'; subst hy'
              have ⟨hge', hmy', hmin'⟩ := ih_lo.1 y' hrec
              have hy_lt : y' < 2 ^ (k + 1) := by have := hmy'.1; omega
              have hy_mod : y' % 2 ^ k = y' := Nat.mod_eq_of_lt hmy'.1
              refine ⟨by omega, ?_, ?_⟩
              · rw [hsplit y' hy_lt]
                refine ⟨fun _ => ?_, by rwa [hy_mod]⟩
                rw [testBit_lt_pow2_self y' k hmy'.1, hvk]
              · intro z hzl hzy hmz
                have hz_low : z < 2 ^ k := by have := hmy'.1; omega
                have hzm := (hsplit z hmz.1).mp hmz
                have hz_mod : z % 2 ^ k = z := Nat.mod_eq_of_lt hz_low
                rw [hz_mod] at hzm
                exact hmin' z (by omega) hzy hzm.2
            | none =>
              refine ⟨fun _ h => by contradiction, ?_⟩
              intro _ z hzl hmz
              have hzm := (hsplit z hmz.1).mp hmz
              have hzk : z.testBit k = false := by rw [hzm.1 hmk, hvk]
              have hz_low : z < 2 ^ k := by
                by_cases hge_z : 2 ^ k ≤ z
                · have hzq : z = 2 ^ k + z % 2 ^ k :=
                    eq_add_mod_of_ge_lt (2 ^ k) z hge_z (by have := hmz.1; omega)
                  rw [hzq, testBit_add_pow2_self _ k (Nat.mod_lt z hpos)] at hzk
                  contradiction
                · omega
              have hz_mod : z % 2 ^ k = z := Nat.mod_eq_of_lt hz_low
              rw [hz_mod] at hzm
              exact ih_lo.2 hrec z (by omega) hzm.2
          · rename_i hlo_hi
            refine ⟨fun _ h => by contradiction, ?_⟩
            intro _ z hzl hmz
            have hzm := (hsplit z hmz.1).mp hmz
            have hzk : z.testBit k = false := by rw [hzm.1 hmk, hvk]
            have hzq : z = 2 ^ k + z % 2 ^ k :=
              eq_add_mod_of_ge_lt (2 ^ k) z (by omega) (by have := hmz.1; omega)
            rw [hzq, testBit_add_pow2_self _ k (Nat.mod_lt z hpos)] at hzk
            contradiction

/-- Exact `O(1)`-equivalent emptiness predicate for `γ_k(v, m) ∩ [lo, hi] ≠ ∅`. -/
def tnumNonEmpty (k v m lo hi : Nat) : Bool :=
  match tnumStepNat k v m lo with
  | some y => decide (y ≤ hi)
  | none   => false

/-- Universal Soundness AND Completeness of `tnumNonEmpty` across all bit widths `k`. -/
theorem tnumNonEmpty_iff (k v m lo hi : Nat) (hwf : TnumNatWF k v m) :
    tnumNonEmpty k v m lo hi = true ↔
      ∃ x, lo ≤ x ∧ x ≤ hi ∧ MatchesTnum k v m x := by
  unfold tnumNonEmpty
  have hspec := tnumStepNat_spec k v m lo hwf
  cases hstep : tnumStepNat k v m lo with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨x, hxlo, _, hmx⟩
    exact hspec.2 hstep x hxlo hmx
  | some y =>
    simp only [decide_eq_true_eq]
    have ⟨hlo_y, hmy, hmin⟩ := hspec.1 y hstep
    constructor
    · intro hyhi
      exact ⟨y, hlo_y, hyhi, hmy⟩
    · rintro ⟨x, hxlo, hxhi, hmx⟩
      by_cases hyx : y ≤ x
      · exact Nat.le_trans hyx hxhi
      · exact False.elim (hmin x hxlo (by omega) hmx)

/-- Concrete zero-axiom witness of arXiv:2611.23584's dead-path empty intersection:
    `tnum` forces bit 0 = 1 (all odd 8-bit numbers), interval `[2, 2]` satisfies naive
    bounds (`1 ≤ 2 ≤ 255`), yet `tnumNonEmpty 8 1 254 2 2 = false`. -/
theorem concrete_empty_intersection_witness :
    tnumNonEmpty 8 1 254 2 2 = false := rfl

end BPFCert.T1
