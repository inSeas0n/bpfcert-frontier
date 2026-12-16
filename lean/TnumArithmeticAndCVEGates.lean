/-
  BPFCert Pillar I — Module T3: Universal Linux `tnum_add` / Shift Soundness
  (Carry-Bracket Proof for All Bit Widths `w`) & Historical Linux eBPF Verifier
  CVE Guard Theorems (`CVE-2020-8835`, `CVE-2021-3490`, `CVE-2022-23222`, `CVE-2023-2163`).

  Pure Init-only Lean 4.37.0: 0 Mathlib, 0 sorryAx, 0 native_decide,
  0 Lean.ofReduceBool / bv_decide, 0 grind.
-/
import TnumGaloisAndStep
import FiveDomainThreeSlab

namespace BPFCert.T3

open BPFCert.T1
open BPFCert.T2

/-- Exact Linux kernel `tnum_add` (from `kernel/bpf/tnum.c`). -/
def tnumAdd {w : Nat} (a b : Tnum w) : Tnum w :=
  let sm    := a.mask + b.mask
  let sv    := a.val + b.val
  let sigma := sm + sv
  let chi   := sigma ^^^ sv
  let mu    := chi ||| a.mask ||| b.mask
  ⟨sv &&& ~~~mu, mu⟩

/-- Exact Linux kernel constant-shift `tnum_lshift` and `tnum_rshift`. -/
def tnumLshift {w : Nat} (a : Tnum w) (s : Nat) : Tnum w :=
  ⟨a.val <<< s, a.mask <<< s⟩

def tnumRshift {w : Nat} (a : Tnum w) (s : Nat) : Tnum w :=
  ⟨a.val >>> s, a.mask >>> s⟩

private theorem mod_two_mul (n p : Nat) :
    n % (2 * p) = 2 * ((n / 2) % p) + n % 2 := by
  have h1 := Nat.div_add_mod (n % (2 * p)) 2
  have h2 : n % (2 * p) / 2 = (n / 2) % p := Nat.mod_mul_right_div_self n 2 p
  have h3 : n % (2 * p) % 2 = n % 2 := Nat.mod_mul_right_mod n 2 p
  rw [h2, h3] at h1
  omega

/-- Disjoint bitmasks satisfy `(v % 2^i) + (m % 2^i) < 2^i` for all `i`. -/
theorem disjoint_mod_sum_lt :
    ∀ (i v m : Nat), (∀ j, j < i → (v.testBit j && m.testBit j) = false) →
      v % 2 ^ i + m % 2 ^ i < 2 ^ i
  | 0, _, _, _ => by simp [Nat.mod_one]
  | i + 1, v, m, hdisj => by
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; omega
    have hih := disjoint_mod_sum_lt i (v / 2) (m / 2) (fun j hj => by
      have h := hdisj (j + 1) (by omega)
      simpa [Nat.testBit_succ] using h)
    have h0 := hdisj 0 (by omega)
    have hv_mod : v % (2 * 2 ^ i) = 2 * ((v / 2) % 2 ^ i) + v % 2 := mod_two_mul v (2 ^ i)
    have hm_mod : m % (2 * 2 ^ i) = 2 * ((m / 2) % 2 ^ i) + m % 2 := mod_two_mul m (2 ^ i)
    have hbit0 : v % 2 + m % 2 ≤ 1 := by
      cases hv0 : v % 2 with
      | zero => omega
      | succ r =>
        have hv1 : v % 2 = 1 := by omega
        have ht_v : v.testBit 0 = true := by simp [Nat.testBit_zero, hv1]
        rw [ht_v] at h0
        simp only [Bool.true_and] at h0
        have hm0 : m % 2 = 0 := by
          simp [Nat.testBit_zero] at h0; omega
        omega
    rw [hpow, hv_mod, hm_mod]
    omega

/-- Decomposition of a concrete `x ∈ γ(v, m)` at prefix `2^i`:
    `v % 2^i ≤ x % 2^i ≤ v % 2^i + m % 2^i`. -/
theorem tnum_mod_bracket :
    ∀ (i v m x : Nat),
      (∀ j, j < i → (v.testBit j && m.testBit j) = false) →
      (∀ j, j < i → m.testBit j = false → x.testBit j = v.testBit j) →
      v % 2 ^ i ≤ x % 2 ^ i ∧ x % 2 ^ i ≤ v % 2 ^ i + m % 2 ^ i
  | 0, _, _, _, _, _ => by simp [Nat.mod_one]
  | i + 1, v, m, x, hdisj, hmatch => by
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; omega
    have ⟨hlo, hhi⟩ := tnum_mod_bracket i (v / 2) (m / 2) (x / 2)
      (fun j hj => by simpa [Nat.testBit_succ] using hdisj (j + 1) (by omega))
      (fun j hj hmj => by
        have h := hmatch (j + 1) (by omega) (by simpa [Nat.testBit_succ] using hmj)
        simpa [Nat.testBit_succ] using h)
    have hv_mod : v % (2 * 2 ^ i) = 2 * ((v / 2) % 2 ^ i) + v % 2 := mod_two_mul v (2 ^ i)
    have hm_mod : m % (2 * 2 ^ i) = 2 * ((m / 2) % 2 ^ i) + m % 2 := mod_two_mul m (2 ^ i)
    have hx_mod : x % (2 * 2 ^ i) = 2 * ((x / 2) % 2 ^ i) + x % 2 := mod_two_mul x (2 ^ i)
    have hbit0 : v % 2 ≤ x % 2 ∧ x % 2 ≤ v % 2 + m % 2 := by
      cases hm0 : m.testBit 0 with
      | false =>
        have hx0 := hmatch 0 (by omega) hm0
        simp [Nat.testBit_zero] at hx0 hm0
        omega
      | true =>
        have h0 := hdisj 0 (by omega)
        rw [hm0] at h0
        simp only [Bool.and_true] at h0
        simp [Nat.testBit_zero] at h0 hm0
        omega
    rw [hpow, hv_mod, hm_mod, hx_mod]
    omega

/-- Bit `i` of a sum `p + q` via exact incoming carry `(p % 2^i + q % 2^i) / 2^i`. -/
private theorem testBit_add_via_carry (p q i : Nat) :
    (p + q).testBit i =
      ((p / 2 ^ i + q / 2 ^ i + (p % 2 ^ i + q % 2 ^ i) / 2 ^ i) % 2 == 1) := by
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hp := Nat.div_add_mod p (2 ^ i)
  have hq := Nat.div_add_mod q (2 ^ i)
  have hsum : p + q = 2 ^ i * (p / 2 ^ i + q / 2 ^ i) + (p % 2 ^ i + q % 2 ^ i) := by
    have : 2 ^ i * (p / 2 ^ i + q / 2 ^ i) = 2 ^ i * (p / 2 ^ i) + 2 ^ i * (q / 2 ^ i) :=
      Nat.mul_add _ _ _
    omega
  rw [hsum, Nat.mul_add_div hpos]
  simp

private theorem bool_xor_eq_false (b1 b2 : Bool) (h : (b1 ^^ b2) = false) : b1 = b2 := by
  revert b1 b2 h; decide

private theorem mod2_eq_of_beq1 (p q : Nat) (h : (p % 2 == 1) = (q % 2 == 1)) : p % 2 = q % 2 := by
  have hp : p % 2 = 0 ∨ p % 2 = 1 := by omega
  have hq : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hp with hp | hp <;> rcases hq with hq | hq <;> simp [hp, hq] at h ⊢

private theorem carry_squeeze (av am bv bm Cv Cxy Cmax : Nat)
    (h1 : Cv ≤ Cxy) (h2 : Cxy ≤ Cmax) (h3 : Cmax ≤ 1)
    (ham : am % 2 = 0) (hbm : bm % 2 = 0)
    (hpar : (av + am + (bv + bm) + Cmax) % 2 = (av + bv + Cv) % 2) :
    Cxy = Cv := by
  omega

/-- Universal Soundness of Linux `tnum_add` across ALL bit widths `w` (including `w = 64` & `w = 32`). -/
theorem tnum_add_sound {w : Nat} {a b : Tnum w} {x y : BitVec w}
    (ha : a.WellFormed) (hb : b.WellFormed)
    (hax : a.Contains x) (hby : b.Contains y) :
    (tnumAdd a b).WellFormed ∧ (tnumAdd a b).Contains (x + y) := by
  refine ⟨?_, ?_⟩
  · unfold Tnum.WellFormed tnumAdd
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_zero]
    cases (((a.mask + b.mask) + (a.val + b.val))[i] ^^ (a.val + b.val)[i] || a.mask[i] || b.mask[i]) <;> simp
  · unfold Tnum.Contains tnumAdd
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_or, BitVec.getElem_xor]
    cases hmu : ((((a.mask + b.mask) + (a.val + b.val))[i] ^^ (a.val + b.val)[i]) ||
                  a.mask[i] || b.mask[i]) with
    | true => simp
    | false =>
      simp only [Bool.not_false, Bool.and_true]
      have ham_i : a.mask[i] = false := by
        cases h1 : a.mask[i] <;> simp_all
      have hbm_i : b.mask[i] = false := by
        cases h1 : b.mask[i] <;> simp_all
      have hchi_i : ((a.mask + b.mask) + (a.val + b.val))[i] = (a.val + b.val)[i] := by
        rw [ham_i, hbm_i, Bool.or_false, Bool.or_false] at hmu
        exact bool_xor_eq_false _ _ hmu
      have htb_modw : ∀ (n : Nat), (n % 2 ^ w).testBit i = n.testBit i := by
        intro n; rw [Nat.testBit_mod_two_pow]; simp [hi]
      have hdisjA : ∀ j, j < i → (a.val.toNat.testBit j && a.mask.toNat.testBit j) = false := by
        intro j hj
        have hjw : j < w := Nat.lt_trans hj hi
        have h0 := congrArg (fun bv : BitVec w => bv[j]) ha
        simp only [BitVec.getElem_and, BitVec.getElem_zero] at h0
        simpa only [BitVec.getElem_eq_testBit_toNat] using h0
      have hdisjB : ∀ j, j < i → (b.val.toNat.testBit j && b.mask.toNat.testBit j) = false := by
        intro j hj
        have hjw : j < w := Nat.lt_trans hj hi
        have h0 := congrArg (fun bv : BitVec w => bv[j]) hb
        simp only [BitVec.getElem_and, BitVec.getElem_zero] at h0
        simpa only [BitVec.getElem_eq_testBit_toNat] using h0
      have hmatchA : ∀ j, j < i → a.mask.toNat.testBit j = false →
          x.toNat.testBit j = a.val.toNat.testBit j := by
        intro j hj hmj
        have hjw : j < w := Nat.lt_trans hj hi
        have h0 := congrArg (fun bv : BitVec w => bv[j]) hax
        simp only [BitVec.getElem_and, BitVec.getElem_not] at h0
        simp only [BitVec.getElem_eq_testBit_toNat] at h0
        rw [hmj] at h0
        simpa using h0
      have hmatchB : ∀ j, j < i → b.mask.toNat.testBit j = false →
          y.toNat.testBit j = b.val.toNat.testBit j := by
        intro j hj hmj
        have hjw : j < w := Nat.lt_trans hj hi
        have h0 := congrArg (fun bv : BitVec w => bv[j]) hby
        simp only [BitVec.getElem_and, BitVec.getElem_not] at h0
        simp only [BitVec.getElem_eq_testBit_toNat] at h0
        rw [hmj] at h0
        simpa using h0
      have hxi : x.toNat.testBit i = a.val.toNat.testBit i := by
        have h0 := congrArg (fun bv : BitVec w => bv[i]) hax
        simp only [BitVec.getElem_and, BitVec.getElem_not, ham_i, Bool.not_false, Bool.and_true] at h0
        simpa [BitVec.getElem_eq_testBit_toNat] using h0
      have hyi : y.toNat.testBit i = b.val.toNat.testBit i := by
        have h0 := congrArg (fun bv : BitVec w => bv[i]) hby
        simp only [BitVec.getElem_and, BitVec.getElem_not, hbm_i, Bool.not_false, Bool.and_true] at h0
        simpa [BitVec.getElem_eq_testBit_toNat] using h0
      have hsumA := disjoint_mod_sum_lt i a.val.toNat a.mask.toNat hdisjA
      have hsumB := disjoint_mod_sum_lt i b.val.toNat b.mask.toNat hdisjB
      have ⟨hloA, hhiA⟩ := tnum_mod_bracket i a.val.toNat a.mask.toNat x.toNat hdisjA hmatchA
      have ⟨hloB, hhiB⟩ := tnum_mod_bracket i b.val.toNat b.mask.toNat y.toNat hdisjB hmatchB
      have hxy_nat : (x + y)[i] = (x.toNat + y.toNat).testBit i := by
        rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_add, htb_modw]
      have hsv_nat : (a.val + b.val)[i] = (a.val.toNat + b.val.toNat).testBit i := by
        rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_add, htb_modw]
      have hsig_nat : ((a.mask + b.mask) + (a.val + b.val))[i] =
          ((a.val.toNat + a.mask.toNat) + (b.val.toNat + b.mask.toNat)).testBit i := by
        rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, htb_modw]
        have hmod : ((a.mask.toNat + b.mask.toNat) % 2 ^ w + (a.val.toNat + b.val.toNat) % 2 ^ w) % 2 ^ w =
            ((a.val.toNat + a.mask.toNat) + (b.val.toNat + b.mask.toNat)) % 2 ^ w := by
          rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        rw [← htb_modw, hmod, htb_modw]
      rw [hxy_nat, hsv_nat]
      rw [hsig_nat, hsv_nat] at hchi_i
      have hP : 0 < 2 ^ i := Nat.two_pow_pos i
      have hmodA : (a.val.toNat + a.mask.toNat) % 2 ^ i = a.val.toNat % 2 ^ i + a.mask.toNat % 2 ^ i := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hsumA]
      have hmodB : (b.val.toNat + b.mask.toNat) % 2 ^ i = b.val.toNat % 2 ^ i + b.mask.toNat % 2 ^ i := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hsumB]
      have hdivA : (a.val.toNat + a.mask.toNat) / 2 ^ i = a.val.toNat / 2 ^ i + a.mask.toNat / 2 ^ i := by
        have h1 := Nat.div_add_mod a.val.toNat (2 ^ i)
        have h2 := Nat.div_add_mod a.mask.toNat (2 ^ i)
        have h3 := Nat.div_add_mod (a.val.toNat + a.mask.toNat) (2 ^ i)
        have hdist : 2 ^ i * (a.val.toNat / 2 ^ i + a.mask.toNat / 2 ^ i) =
            2 ^ i * (a.val.toNat / 2 ^ i) + 2 ^ i * (a.mask.toNat / 2 ^ i) := Nat.mul_add _ _ _
        have : 2 ^ i * ((a.val.toNat + a.mask.toNat) / 2 ^ i) =
            2 ^ i * (a.val.toNat / 2 ^ i + a.mask.toNat / 2 ^ i) := by omega
        exact Nat.eq_of_mul_eq_mul_left hP this
      have hdivB : (b.val.toNat + b.mask.toNat) / 2 ^ i = b.val.toNat / 2 ^ i + b.mask.toNat / 2 ^ i := by
        have h1 := Nat.div_add_mod b.val.toNat (2 ^ i)
        have h2 := Nat.div_add_mod b.mask.toNat (2 ^ i)
        have h3 := Nat.div_add_mod (b.val.toNat + b.mask.toNat) (2 ^ i)
        have hdist : 2 ^ i * (b.val.toNat / 2 ^ i + b.mask.toNat / 2 ^ i) =
            2 ^ i * (b.val.toNat / 2 ^ i) + 2 ^ i * (b.mask.toNat / 2 ^ i) := Nat.mul_add _ _ _
        have : 2 ^ i * ((b.val.toNat + b.mask.toNat) / 2 ^ i) =
            2 ^ i * (b.val.toNat / 2 ^ i + b.mask.toNat / 2 ^ i) := by omega
        exact Nat.eq_of_mul_eq_mul_left hP this
      have hCv_le_Cxy :
          (a.val.toNat % 2 ^ i + b.val.toNat % 2 ^ i) / 2 ^ i ≤
          (x.toNat % 2 ^ i + y.toNat % 2 ^ i) / 2 ^ i :=
        Nat.div_le_div_right (by omega)
      have hCxy_le_Cmax :
          (x.toNat % 2 ^ i + y.toNat % 2 ^ i) / 2 ^ i ≤
          ((a.val.toNat + a.mask.toNat) % 2 ^ i + (b.val.toNat + b.mask.toNat) % 2 ^ i) / 2 ^ i := by
        apply Nat.div_le_div_right
        rw [hmodA, hmodB]; omega
      have hCmax_le_1 :
          ((a.val.toNat + a.mask.toNat) % 2 ^ i + (b.val.toNat + b.mask.toNat) % 2 ^ i) / 2 ^ i ≤ 1 := by
        have hlt2P : (a.val.toNat + a.mask.toNat) % 2 ^ i + (b.val.toNat + b.mask.toNat) % 2 ^ i < 2 ^ i * 2 := by
          rw [hmodA, hmodB]; omega
        have hlt2 := Nat.div_lt_of_lt_mul hlt2P
        omega
      have ham_div_even : (a.mask.toNat / 2 ^ i) % 2 = 0 := by
        have h : a.mask.toNat.testBit i = false := by
          simpa [BitVec.getElem_eq_testBit_toNat] using ham_i
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at h
        simp at h
        exact h
      have hbm_div_even : (b.mask.toNat / 2 ^ i) % 2 = 0 := by
        have h : b.mask.toNat.testBit i = false := by
          simpa [BitVec.getElem_eq_testBit_toNat] using hbm_i
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at h
        simp at h
        exact h
      have hxd_mod2 : (x.toNat / 2 ^ i) % 2 = (a.val.toNat / 2 ^ i) % 2 := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at hxi
        exact mod2_eq_of_beq1 _ _ (by simpa using hxi)
      have hyd_mod2 : (y.toNat / 2 ^ i) % 2 = (b.val.toNat / 2 ^ i) % 2 := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at hyi
        exact mod2_eq_of_beq1 _ _ (by simpa using hyi)
      rw [testBit_add_via_carry, testBit_add_via_carry] at hchi_i ⊢
      rw [hdivA, hdivB] at hchi_i
      have hC_eq :
          (x.toNat % 2 ^ i + y.toNat % 2 ^ i) / 2 ^ i =
          (a.val.toNat % 2 ^ i + b.val.toNat % 2 ^ i) / 2 ^ i := by
        have hpar :
            (a.val.toNat / 2 ^ i + a.mask.toNat / 2 ^ i + (b.val.toNat / 2 ^ i + b.mask.toNat / 2 ^ i) +
              ((a.val.toNat + a.mask.toNat) % 2 ^ i + (b.val.toNat + b.mask.toNat) % 2 ^ i) / 2 ^ i) % 2 =
            (a.val.toNat / 2 ^ i + b.val.toNat / 2 ^ i +
              (a.val.toNat % 2 ^ i + b.val.toNat % 2 ^ i) / 2 ^ i) % 2 :=
          mod2_eq_of_beq1 _ _ hchi_i
        exact carry_squeeze
          (a.val.toNat / 2 ^ i) (a.mask.toNat / 2 ^ i)
          (b.val.toNat / 2 ^ i) (b.mask.toNat / 2 ^ i)
          ((a.val.toNat % 2 ^ i + b.val.toNat % 2 ^ i) / 2 ^ i)
          ((x.toNat % 2 ^ i + y.toNat % 2 ^ i) / 2 ^ i)
          (((a.val.toNat + a.mask.toNat) % 2 ^ i + (b.val.toNat + b.mask.toNat) % 2 ^ i) / 2 ^ i)
          hCv_le_Cxy hCxy_le_Cmax hCmax_le_1 ham_div_even hbm_div_even hpar
      have hfinal :
          (x.toNat / 2 ^ i + y.toNat / 2 ^ i + (x.toNat % 2 ^ i + y.toNat % 2 ^ i) / 2 ^ i) % 2 =
          (a.val.toNat / 2 ^ i + b.val.toNat / 2 ^ i + (a.val.toNat % 2 ^ i + b.val.toNat % 2 ^ i) / 2 ^ i) % 2 := by
        omega
      rw [hfinal]

/-- Universal Soundness of constant logical left-shift `tnumLshift`. -/
theorem tnum_lshift_sound {w : Nat} {a : Tnum w} {x : BitVec w} (s : Nat)
    (ha : a.WellFormed) (hax : a.Contains x) :
    (tnumLshift a s).WellFormed ∧ (tnumLshift a s).Contains (x <<< s) := by
  refine ⟨?_, ?_⟩
  · unfold Tnum.WellFormed tnumLshift
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_zero]
    by_cases hlt : i < s
    · simp [hlt]
    · have h0 := congrArg (fun bv : BitVec w => bv[i - s]) ha
      simp only [BitVec.getElem_and, BitVec.getElem_zero] at h0
      simp only [hlt, Bool.not_false, Bool.true_and, decide_false]
      exact h0
  · unfold Tnum.Contains tnumLshift
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_shiftLeft]
    by_cases hlt : i < s
    · simp [hlt]
    · have h0 := congrArg (fun bv : BitVec w => bv[i - s]) hax
      simp only [BitVec.getElem_and, BitVec.getElem_not] at h0
      simp only [hlt, Bool.not_false, Bool.true_and, decide_false]
      exact h0

/-- Universal Soundness of constant logical right-shift `tnumRshift`. -/
theorem tnum_rshift_sound {w : Nat} {a : Tnum w} {x : BitVec w} (s : Nat)
    (ha : a.WellFormed) (hax : a.Contains x) :
    (tnumRshift a s).WellFormed ∧ (tnumRshift a s).Contains (x >>> s) := by
  refine ⟨?_, ?_⟩
  · unfold Tnum.WellFormed tnumRshift
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight, BitVec.getElem_zero]
    by_cases hlt : s + i < w
    · have h0 := congrArg (fun bv : BitVec w => bv[s + i]) ha
      simp only [BitVec.getElem_and, BitVec.getElem_zero] at h0
      rw [BitVec.getLsbD_eq_getElem hlt, BitVec.getLsbD_eq_getElem hlt]
      exact h0
    · rw [BitVec.getLsbD_of_ge a.val (s + i) (by omega)]
      simp
  · unfold Tnum.Contains tnumRshift
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_ushiftRight]
    by_cases hlt : s + i < w
    · have h0 := congrArg (fun bv : BitVec w => bv[s + i]) hax
      simp only [BitVec.getElem_and, BitVec.getElem_not] at h0
      rw [BitVec.getLsbD_eq_getElem hlt, BitVec.getLsbD_eq_getElem hlt, BitVec.getLsbD_eq_getElem hlt]
      exact h0
    · rw [BitVec.getLsbD_of_ge x (s + i) (by omega), BitVec.getLsbD_of_ge a.val (s + i) (by omega)]
      simp

/-! ### Historical Linux eBPF Verifier CVE Guard Theorems & Zero-Axiom Witnesses -/

/-- Register type tag enforcing CVE-2022-23222 (`*_OR_NULL` pointer arithmetic prohibition). -/
inductive RegTag where
  | scalar
  | ptrValid
  | ptrOrNull
  | uninit
  deriving DecidableEq, Repr

def RegTag.safeForPtrArith : RegTag → Bool
  | .ptrValid => true
  | _         => false

def RegTag.refineNonNull : RegTag → RegTag
  | .ptrOrNull => .ptrValid
  | t          => t

/-- CVE-2022-23222 Guard: `PtrOrNull` is forbidden from pointer arithmetic until refined non-null. -/
theorem cve_2022_23222_null_check_required :
    RegTag.ptrOrNull.safeForPtrArith = false ∧
    RegTag.ptrOrNull.refineNonNull.safeForPtrArith = true :=
  ⟨rfl, rfl⟩

/-- CVE-2021-3490 Cure: Certified ALU32 bitwise AND bounds soundness over 32-bit subregisters. -/
theorem cve_2021_3490_alu32_and_bounds_sound {a b : Tnum 32} {x y : BitVec 32}
    (ha : a.WellFormed) (hb : b.WellFormed) (hax : a.Contains x) (hby : b.Contains y) :
    (Tnum.band a b).minVal.toNat ≤ (x &&& y).toNat ∧
    (x &&& y).toNat ≤ (Tnum.band a b).maxVal.toNat := by
  have ⟨hwf, hc⟩ := tnum_and_sound ha hb hax hby
  exact tnum_contains_bounds hwf hc

/-- CVE-2023-2163 & arXiv:2611.23584 Cure: `reg_bounds_sync` cannot invert `[umin, umax]`
    whenever guarded by `reg5DNonEmpty`. -/
theorem cve_2023_2163_sync_nonempty_no_inversion (st : RegState5D)
    (hwf : st.WellFormed) (hne : reg5DNonEmpty st = true) :
    max st.umin st.tnumVal ≤ min st.umax (st.tnumVal + st.tnumMask) := by
  have ⟨x, hx⟩ := (reg5DNonEmpty_iff st hwf).mp hne
  have h1 : st.umin ≤ x := hx.2.1
  have h2 : x ≤ st.umax := hx.2.2.1
  have hval : st.tnumVal ≤ x := by
    apply nat_le_of_testBit_imp 64 st.tnumVal x hwf.1.1 hx.1.1
    intro i hi
    by_cases hlt : i < 64
    · cases hmi : st.tnumMask.testBit i
      · rw [hx.1.2 i hlt hmi]; exact hi
      · have hbad := hwf.1.2.2 i hlt
        rw [hi, hmi] at hbad; contradiction
    · have hz : st.tnumVal.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hwf.1.1 (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hz] at hi; contradiction
  have hmax : x ≤ st.tnumVal + st.tnumMask := by
    have ⟨_, hhi⟩ := tnum_mod_bracket 64 st.tnumVal st.tnumMask x hwf.1.2.2 hx.1.2
    have hxv : x % 2 ^ 64 = x := Nat.mod_eq_of_lt hx.1.1
    have hvv : st.tnumVal % 2 ^ 64 = st.tnumVal := Nat.mod_eq_of_lt hwf.1.1
    have hmv : st.tnumMask % 2 ^ 64 = st.tnumMask := Nat.mod_eq_of_lt hwf.1.2.1
    omega
  omega

/-- Concrete zero-axiom witness refuting buggy carry-omitting `tnum_add` (`mu = a.mask ||| b.mask`). -/
theorem concrete_buggy_tnum_add_no_carry_witness :
    let a : Tnum 8 := ⟨0#8, 1#8⟩
    let b : Tnum 8 := ⟨1#8, 0#8⟩
    let x : BitVec 8 := 1#8
    let y : BitVec 8 := 1#8
    let bugMu := a.mask ||| b.mask
    let bugRes : Tnum 8 := ⟨(a.val + b.val) &&& ~~~bugMu, bugMu⟩
    (a.val &&& a.mask == 0#8) = true ∧ (b.val &&& b.mask == 0#8) = true ∧
    ((x &&& ~~~a.mask) == a.val) = true ∧ ((y &&& ~~~b.mask) == b.val) = true ∧
    (((x + y) &&& ~~~bugRes.mask) == bugRes.val) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete zero-axiom witness of CVE-2020-8835 naive 64→32 truncation escape. -/
theorem concrete_cve_2020_8835_witness :
    let lo : Nat := 0
    let hi : Nat := POW32 + 1
    let c  : Nat := POW32 - 1
    lo ≤ c ∧ c ≤ hi ∧ lo % POW32 ≤ hi % POW32 ∧ ¬(c % POW32 ≤ hi % POW32) := by
  decide

end BPFCert.T3
