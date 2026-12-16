/-
  BPFCert Pillar I — Module T2: Five-Domain eBPF Abstract State (tnum × u64 × s64 × u32 × s32),
  Exact Signed-to-Unsigned Interval Decomposition, Universal 3-Slab Constructive Joint
  Emptiness Theorem, and Certified hi32-Guarded 64→32 Projection (CVE-2020-8835 Cure).

  Pure Init-only Lean 4.37.0: 0 Mathlib, 0 sorryAx, 0 native_decide,
  0 Lean.ofReduceBool / bv_decide, 0 grind.
-/
import TnumGaloisAndStep

namespace BPFCert.T2

open BPFCert.T1

def POW32 : Nat := 2 ^ 32
def POW64 : Nat := 2 ^ 64
def SIGN32 : Nat := 2 ^ 31
def SIGN64 : Nat := 2 ^ 63

/-- Convert unsigned `w`-bit integer `x < 2^w` to two's-complement signed `Int`. -/
def toSigned (w x : Nat) : Int :=
  if x < 2 ^ (w - 1) then (x : Int) else (x : Int) - (2 ^ w : Nat)

/-- Split signed `w`-bit interval `[smin, smax]` (`-(2^(w-1)) ≤ smin ≤ smax < 2^(w-1)`)
    into at most two disjoint unsigned intervals inside `[0, 2^w - 1]`. -/
def splitSignedToUnsigned (w : Nat) (smin smax : Int) : List (Nat × Nat) :=
  if smin > smax then
    []
  else if smin < 0 && smax ≥ 0 then
    [(0, smax.toNat), ((smin + (2 ^ w : Nat)).toNat, 2 ^ w - 1)]
  else if smax < 0 then
    [((smin + (2 ^ w : Nat)).toNat, (smax + (2 ^ w : Nat)).toNat)]
  else
    [(smin.toNat, smax.toNat)]

/-- Intersect an unsigned interval `[lo, hi]` with a list of unsigned intervals. -/
def intersectIntervalList (lo hi : Nat) (pieces : List (Nat × Nat)) : List (Nat × Nat) :=
  pieces.filterMap fun p =>
    if max lo p.1 ≤ min hi p.2 then some (max lo p.1, min hi p.2) else none

/-- Exact `w`-bit signed-to-unsigned split soundness & completeness (`w ≥ 1`). -/
theorem splitSignedToUnsigned_iff (w : Nat) (hw : 1 ≤ w) (smin smax : Int)
    (hsmin : -((2 ^ (w - 1) : Nat) : Int) ≤ smin)
    (hsmax : smax < ((2 ^ (w - 1) : Nat) : Int))
    (x : Nat) (hx : x < 2 ^ w) :
    (smin ≤ toSigned w x ∧ toSigned w x ≤ smax) ↔
      ∃ p ∈ splitSignedToUnsigned w smin smax, p.1 ≤ x ∧ x ≤ p.2 := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    have : w = (w - 1) + 1 := by omega
    conv => lhs; rw [this]
    rw [Nat.pow_succ]; omega
  unfold splitSignedToUnsigned toSigned
  by_cases hgt : smin > smax
  · simp [hgt]; omega
  · simp only [hgt, ↓reduceIte]
    by_cases hcross : smin < 0 ∧ smax ≥ 0
    · have hc_b : (decide (smin < 0) && decide (smax ≥ 0)) = true := by
        simp [hcross.1, hcross.2]
      simp only [hc_b, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hlt : x < 2 ^ (w - 1)
        · simp only [hlt, ↓reduceIte] at h1 h2
          exact ⟨(0, smax.toNat), Or.inl rfl, by omega, by omega⟩
        · simp only [hlt, ↓reduceIte] at h1 h2
          exact ⟨((smin + (2 ^ w : Nat)).toNat, 2 ^ w - 1), Or.inr rfl, by omega, by omega⟩
      · rintro ⟨p, (rfl | rfl), h1, h2⟩
        · have hxlow : x < 2 ^ (w - 1) := by omega
          simp only [hxlow, ↓reduceIte]; omega
        · have hxhi : ¬(x < 2 ^ (w - 1)) := by omega
          simp only [hxhi, ↓reduceIte]; omega
    · have hc_b : (decide (smin < 0) && decide (smax ≥ 0)) = false := by
        cases h1 : decide (smin < 0) <;> cases h2 : decide (smax ≥ 0)
        · rfl
        · rfl
        · rfl
        · exact False.elim (hcross ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩)
      simp only [hc_b, Bool.false_eq_true, ↓reduceIte]
      by_cases hneg : smax < 0
      · simp only [hneg, ↓reduceIte, List.mem_singleton]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hlt : x < 2 ^ (w - 1)
          · simp only [hlt, ↓reduceIte] at h1 h2; omega
          · simp only [hlt, ↓reduceIte] at h1 h2
            exact ⟨((smin + (2 ^ w : Nat)).toNat, (smax + (2 ^ w : Nat)).toNat), rfl, by omega, by omega⟩
        · rintro ⟨p, rfl, h1, h2⟩
          have hxhi : ¬(x < 2 ^ (w - 1)) := by omega
          simp only [hxhi, ↓reduceIte]; omega
      · simp only [hneg, ↓reduceIte, List.mem_singleton]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hlt : x < 2 ^ (w - 1)
          · simp only [hlt, ↓reduceIte] at h1 h2
            exact ⟨(smin.toNat, smax.toNat), rfl, by omega, by omega⟩
          · simp only [hlt, ↓reduceIte] at h1 h2; omega
        · rintro ⟨p, rfl, h1, h2⟩
          have hxlow : x < 2 ^ (w - 1) := by omega
          simp only [hxlow, ↓reduceIte]; omega

theorem intersectIntervalList_iff (lo hi : Nat) (pieces : List (Nat × Nat)) (x : Nat) :
    (lo ≤ x ∧ x ≤ hi ∧ ∃ p ∈ pieces, p.1 ≤ x ∧ x ≤ p.2) ↔
      ∃ q ∈ intersectIntervalList lo hi pieces, q.1 ≤ x ∧ x ≤ q.2 := by
  unfold intersectIntervalList
  constructor
  · rintro ⟨h1, h2, p, hp, h3, h4⟩
    have hle : max lo p.1 ≤ min hi p.2 := by omega
    refine ⟨(max lo p.1, min hi p.2), ?_, by omega, by omega⟩
    rw [List.mem_filterMap]
    exact ⟨p, hp, by simp [hle]⟩
  · rintro ⟨q, hq, h1, h2⟩
    rw [List.mem_filterMap] at hq
    rcases hq with ⟨p, hp, hqp⟩
    split at hqp
    · injection hqp with heq
      subst heq
      exact ⟨by omega, by omega, p, hp, by omega, by omega⟩
    · contradiction

theorem intersectIntervalList_snd_le (lo hi : Nat) (pieces : List (Nat × Nat)) {q : Nat × Nat}
    (hq : q ∈ intersectIntervalList lo hi pieces) : q.2 ≤ hi := by
  unfold intersectIntervalList at hq
  rw [List.mem_filterMap] at hq
  rcases hq with ⟨p, _, hqp⟩
  split at hqp
  · injection hqp with heq
    subst heq
    omega
  · contradiction

/-! ### Exact 3-Slab Constructive Joint Emptiness Theorem (`tnum × u64 × u32`) -/

/-- Exact 64-bit `tnum` factorization into independent `(hi32, lo32)` 32-bit `tnum`s. -/
theorem matchesTnum64_iff_split32 (v m x : Nat) (hx : x < POW64) :
    MatchesTnum 64 v m x ↔
      MatchesTnum 32 (v / POW32) (m / POW32) (x / POW32) ∧
      MatchesTnum 32 (v % POW32) (m % POW32) (x % POW32) := by
  have hpow64 : POW64 = POW32 * POW32 := by decide
  have hpos32 : 0 < POW32 := by decide
  have hdiv_lt : x / POW32 < POW32 := by
    rw [hpow64] at hx
    exact Nat.div_lt_of_lt_mul hx
  have hmod_lt : x % POW32 < POW32 := Nat.mod_lt x hpos32
  have htb_div : ∀ n i, (n / POW32).testBit i = n.testBit (i + 32) := by
    intro n i
    simp only [POW32, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
    rw [← Nat.pow_add, Nat.add_comm 32 i]
  have htb_mod : ∀ n i, i < 32 → (n % POW32).testBit i = n.testBit i := by
    intro n i hi
    simp only [POW32]
    rw [Nat.testBit_mod_two_pow]
    simp [hi]
  constructor
  · intro hm
    refine ⟨⟨hdiv_lt, fun i hi hmi => ?_⟩, ⟨hmod_lt, fun i hi hmi => ?_⟩⟩
    · rw [htb_div] at hmi ⊢
      rw [htb_div]
      exact hm.2 (i + 32) (by omega) hmi
    · rw [htb_mod m i hi] at hmi
      rw [htb_mod x i hi, htb_mod v i hi]
      exact hm.2 i (by omega) hmi
  · rintro ⟨hhi, hlo⟩
    refine ⟨hx, fun i hi hmi => ?_⟩
    by_cases hilt : i < 32
    · have hmi' : (m % POW32).testBit i = false := by rw [htb_mod m i hilt]; exact hmi
      have h := hlo.2 i hilt hmi'
      rwa [htb_mod x i hilt, htb_mod v i hilt] at h
    · have hi' : i - 32 < 32 := by omega
      have heq : (i - 32) + 32 = i := by omega
      have hmi' : (m / POW32).testBit (i - 32) = false := by rw [htb_div, heq]; exact hmi
      have h := hhi.2 (i - 32) hi' hmi'
      rwa [htb_div, htb_div, heq] at h

theorem tnumNatWF64_split32 (v m : Nat) (hwf : TnumNatWF 64 v m) :
    TnumNatWF 32 (v / POW32) (m / POW32) ∧ TnumNatWF 32 (v % POW32) (m % POW32) := by
  have hpow64 : POW64 = POW32 * POW32 := by decide
  have hpos32 : 0 < POW32 := by decide
  have htb_div : ∀ n i, (n / POW32).testBit i = n.testBit (i + 32) := by
    intro n i
    simp only [POW32, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
    rw [← Nat.pow_add, Nat.add_comm 32 i]
  have htb_mod : ∀ n i, i < 32 → (n % POW32).testBit i = n.testBit i := by
    intro n i hi
    simp only [POW32]; rw [Nat.testBit_mod_two_pow]; simp [hi]
  refine ⟨⟨?_, ?_, fun i hi => ?_⟩, ⟨Nat.mod_lt _ hpos32, Nat.mod_lt _ hpos32, fun i hi => ?_⟩⟩
  · have h1 : v < POW32 * POW32 := by rw [← hpow64]; exact hwf.1
    exact Nat.div_lt_of_lt_mul h1
  · have h2 : m < POW32 * POW32 := by rw [← hpow64]; exact hwf.2.1
    exact Nat.div_lt_of_lt_mul h2
  · rw [htb_div, htb_div]; exact hwf.2.2 (i + 32) (by omega)
  · rw [htb_mod v i hi, htb_mod m i hi]; exact hwf.2.2 i (by omega)

/-- Exact `O(1)` 3-Slab decision procedure for `∃ x ∈ γ_64(v, m) ∩ [A, B]` with `lo32(x) ∈ [a, b]`.
    Uses strictly 32-bit `tnumNonEmpty` calls (maps 16-wide directly onto AVX-512 `ZMM16`). -/
def box64_32_nonEmpty (v m A B a b : Nat) : Bool :=
  if A > B || a > b then
    false
  else
    let hv := v / POW32; let hm := m / POW32
    let lv := v % POW32; let lm := m % POW32
    let hA := A / POW32; let lA := A % POW32
    let hB := B / POW32; let lB := B % POW32
    if hA = hB then
      tnumNonEmpty 32 hv hm hA hA &&
      tnumNonEmpty 32 lv lm (max lA a) (min lB b)
    else
      let slab1 := tnumNonEmpty 32 hv hm hA hA &&
                   tnumNonEmpty 32 lv lm (max lA a) b
      let slab2 := decide (hA + 1 < hB) &&
                   tnumNonEmpty 32 hv hm (hA + 1) (hB - 1) &&
                   tnumNonEmpty 32 lv lm a b
      let slab3 := tnumNonEmpty 32 hv hm hB hB &&
                   tnumNonEmpty 32 lv lm a (min lB b)
      slab1 || slab2 || slab3

/-- Universal Soundness AND Constructive Completeness of the 3-Slab Joint Emptiness Theorem. -/
theorem box64_32_nonEmpty_iff (v m A B a b : Nat)
    (hwf : TnumNatWF 64 v m) (_hB64 : B < POW64) (_hb32 : b < POW32) :
    box64_32_nonEmpty v m A B a b = true ↔
      ∃ x, MatchesTnum 64 v m x ∧ A ≤ x ∧ x ≤ B ∧ a ≤ x % POW32 ∧ x % POW32 ≤ b := by
  have ⟨hwfHi, hwfLo⟩ := tnumNatWF64_split32 v m hwf
  have hpow64 : POW64 = POW32 * POW32 := by decide
  have hpos32 : 0 < POW32 := by decide
  unfold box64_32_nonEmpty
  by_cases hbad : A > B ∨ a > b
  · have hb_flag : (decide (A > B) || decide (a > b)) = true := by
      rcases hbad with h | h <;> simp [h]
    simp only [hb_flag, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨x, _, hAx, hxB, hal, hlb⟩; omega
  · have hAB : A ≤ B := by omega
    have hab : a ≤ b := by omega
    have hb_flag : (decide (A > B) || decide (a > b)) = false := by
      simp [Nat.not_lt.mpr hAB, Nat.not_lt.mpr hab]
    simp only [hb_flag, Bool.false_eq_true, ↓reduceIte]
    have hA_eq : POW32 * (A / POW32) + A % POW32 = A := Nat.div_add_mod A POW32
    have hB_eq : POW32 * (B / POW32) + B % POW32 = B := Nat.div_add_mod B POW32
    have hA_le_hB : A / POW32 ≤ B / POW32 := Nat.div_le_div_right hAB
    have hcombine : ∀ H L, H < POW32 → L < POW32 →
        MatchesTnum 32 (v / POW32) (m / POW32) H →
        MatchesTnum 32 (v % POW32) (m % POW32) L →
        let x := POW32 * H + L
        x < POW64 ∧ x / POW32 = H ∧ x % POW32 = L ∧ MatchesTnum 64 v m x := by
      intro H L hH hL hmH hmL
      dsimp only
      have hx64 : POW32 * H + L < POW64 := by
        rw [hpow64]
        have h1 : POW32 * (H + 1) ≤ POW32 * POW32 := Nat.mul_le_mul_left POW32 hH
        have h2 : POW32 * H + POW32 ≤ POW32 * POW32 := by
          simpa [Nat.mul_succ] using h1
        omega
      have hdiv : (POW32 * H + L) / POW32 = H := by
        rw [Nat.mul_add_div hpos32, Nat.div_eq_of_lt hL, Nat.add_zero]
      have hmod : (POW32 * H + L) % POW32 = L := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hL]
      refine ⟨hx64, hdiv, hmod, ?_⟩
      rw [matchesTnum64_iff_split32 v m (POW32 * H + L) hx64, hdiv, hmod]
      exact ⟨hmH, hmL⟩
    by_cases hsame : A / POW32 = B / POW32
    · simp only [hsame, ↓reduceIte, Bool.and_eq_true,
        tnumNonEmpty_iff 32 _ _ _ _ hwfHi, tnumNonEmpty_iff 32 _ _ _ _ hwfLo]
      constructor
      · rintro ⟨⟨H, hH1, hH2, hmH⟩, ⟨L, hL1, hL2, hmL⟩⟩
        have hHeq : H = B / POW32 := by omega
        subst hHeq
        have ⟨_, _, hmod, hmx⟩ := hcombine (B / POW32) L hmH.1 hmL.1 hmH hmL
        have hA_eq' : POW32 * (B / POW32) + A % POW32 = A := by rw [← hsame]; exact hA_eq
        exact ⟨POW32 * (B / POW32) + L, hmx, by omega, by omega, by omega, by omega⟩
      · rintro ⟨x, hmx, hAx, hxB, hal, hlb⟩
        have ⟨hmH, hmL⟩ := (matchesTnum64_iff_split32 v m x hmx.1).mp hmx
        have hx_eq : POW32 * (x / POW32) + x % POW32 = x := Nat.div_add_mod x POW32
        have hxdiv_ge : A / POW32 ≤ x / POW32 := Nat.div_le_div_right hAx
        have hxdiv_le : x / POW32 ≤ B / POW32 := Nat.div_le_div_right hxB
        have hxdiv : x / POW32 = B / POW32 := by omega
        have hA_eq' : POW32 * (B / POW32) + A % POW32 = A := by rw [← hsame]; exact hA_eq
        have hx_eq' : POW32 * (B / POW32) + x % POW32 = x := by rw [← hxdiv]; exact hx_eq
        refine ⟨⟨x / POW32, by omega, by omega, hmH⟩, ⟨x % POW32, ?_, ?_, hmL⟩⟩
        · have : A % POW32 ≤ x % POW32 := by omega
          omega
        · have : x % POW32 ≤ B % POW32 := by omega
          omega
    · have hlt : A / POW32 < B / POW32 := by omega
      simp only [hsame, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        tnumNonEmpty_iff 32 _ _ _ _ hwfHi, tnumNonEmpty_iff 32 _ _ _ _ hwfLo]
      constructor
      · rintro ((⟨⟨H, hH1, hH2, hmH⟩, ⟨L, hL1, hL2, hmL⟩⟩ |
                 ⟨⟨hgap, ⟨H, hH1, hH2, hmH⟩⟩, ⟨L, hL1, hL2, hmL⟩⟩) |
                ⟨⟨H, hH1, hH2, hmH⟩, ⟨L, hL1, hL2, hmL⟩⟩)
        · have hHeq : H = A / POW32 := by omega
          subst hHeq
          have ⟨_, _, hmod, hmx⟩ := hcombine (A / POW32) L hmH.1 hmL.1 hmH hmL
          have hstep_B : POW32 * (A / POW32 + 1) ≤ POW32 * (B / POW32) :=
            Nat.mul_le_mul_left POW32 hlt
          have hLlt : L < POW32 := hmL.1
          have : POW32 * (A / POW32) + POW32 ≤ POW32 * (B / POW32) := by
            simpa [Nat.mul_succ] using hstep_B
          exact ⟨POW32 * (A / POW32) + L, hmx, by omega, by omega, by omega, by omega⟩
        · have ⟨_, _, hmod, hmx⟩ := hcombine H L hmH.1 hmL.1 hmH hmL
          have hstep_A : POW32 * (A / POW32 + 1) ≤ POW32 * H :=
            Nat.mul_le_mul_left POW32 hH1
          have hstep_B : POW32 * (H + 1) ≤ POW32 * (B / POW32) := by
            have hH_lt : H + 1 ≤ B / POW32 :=
              Nat.add_le_of_le_sub (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hlt)) hH2
            exact Nat.mul_le_mul_left POW32 hH_lt
          have hAlt : A % POW32 < POW32 := Nat.mod_lt A hpos32
          have hLlt : L < POW32 := hmL.1
          have : POW32 * (A / POW32) + POW32 ≤ POW32 * H := by
            simpa [Nat.mul_succ] using hstep_A
          have : POW32 * H + POW32 ≤ POW32 * (B / POW32) := by
            simpa [Nat.mul_succ] using hstep_B
          exact ⟨POW32 * H + L, hmx, by omega, by omega, by omega, by omega⟩
        · have hHeq : H = B / POW32 := by omega
          subst hHeq
          have ⟨_, _, hmod, hmx⟩ := hcombine (B / POW32) L hmH.1 hmL.1 hmH hmL
          have hstep_A : POW32 * (A / POW32 + 1) ≤ POW32 * (B / POW32) :=
            Nat.mul_le_mul_left POW32 hlt
          have hAlt : A % POW32 < POW32 := Nat.mod_lt A hpos32
          have : POW32 * (A / POW32) + POW32 ≤ POW32 * (B / POW32) := by
            simpa [Nat.mul_succ] using hstep_A
          exact ⟨POW32 * (B / POW32) + L, hmx, by omega, by omega, by omega, by omega⟩
      · rintro ⟨x, hmx, hAx, hxB, hal, hlb⟩
        have ⟨hmH, hmL⟩ := (matchesTnum64_iff_split32 v m x hmx.1).mp hmx
        have hx_eq : POW32 * (x / POW32) + x % POW32 = x := Nat.div_add_mod x POW32
        have hxdiv_ge : A / POW32 ≤ x / POW32 := Nat.div_le_div_right hAx
        have hxdiv_le : x / POW32 ≤ B / POW32 := Nat.div_le_div_right hxB
        by_cases h1 : x / POW32 = A / POW32
        · left; left
          have hx_eq' : POW32 * (A / POW32) + x % POW32 = x := by rw [← h1]; exact hx_eq
          have : A % POW32 ≤ x % POW32 := by omega
          exact ⟨⟨x / POW32, by omega, by omega, hmH⟩, ⟨x % POW32, by omega, hlb, hmL⟩⟩
        · by_cases h3 : x / POW32 = B / POW32
          · right
            have hx_eq' : POW32 * (B / POW32) + x % POW32 = x := by rw [← h3]; exact hx_eq
            have : x % POW32 ≤ B % POW32 := by omega
            exact ⟨⟨x / POW32, by omega, by omega, hmH⟩, ⟨x % POW32, hal, by omega, hmL⟩⟩
          · left; right
            exact ⟨⟨by omega, ⟨x / POW32, by omega, by omega, hmH⟩⟩, ⟨x % POW32, hal, hlb, hmL⟩⟩

/-! ### Full 5-Domain eBPF Register State & Joint Emptiness Soundness/Completeness -/

structure RegState5D where
  tnumVal  : Nat
  tnumMask : Nat
  umin     : Nat
  umax     : Nat
  smin     : Int
  smax     : Int
  u32Min   : Nat
  u32Max   : Nat
  s32Min   : Int
  s32Max   : Int
  deriving DecidableEq, Repr

def RegState5D.WellFormed (st : RegState5D) : Prop :=
  TnumNatWF 64 st.tnumVal st.tnumMask ∧
  st.umax < POW64 ∧
  st.u32Max < POW32 ∧
  -((SIGN64 : Nat) : Int) ≤ st.smin ∧ st.smax < ((SIGN64 : Nat) : Int) ∧
  -((SIGN32 : Nat) : Int) ≤ st.s32Min ∧ st.s32Max < ((SIGN32 : Nat) : Int)

def RegState5D.Contains (st : RegState5D) (x : Nat) : Prop :=
  MatchesTnum 64 st.tnumVal st.tnumMask x ∧
  st.umin ≤ x ∧ x ≤ st.umax ∧
  st.smin ≤ toSigned 64 x ∧ toSigned 64 x ≤ st.smax ∧
  st.u32Min ≤ x % POW32 ∧ x % POW32 ≤ st.u32Max ∧
  st.s32Min ≤ toSigned 32 (x % POW32) ∧ toSigned 32 (x % POW32) ≤ st.s32Max

/-- Exact `O(1)` 5-Domain Joint Emptiness Check (at most `2 × 2 = 4` unsigned box pairs). -/
def reg5DNonEmpty (st : RegState5D) : Bool :=
  let u64Boxes := intersectIntervalList st.umin st.umax (splitSignedToUnsigned 64 st.smin st.smax)
  let u32Boxes := intersectIntervalList st.u32Min st.u32Max (splitSignedToUnsigned 32 st.s32Min st.s32Max)
  u64Boxes.any fun p =>
    u32Boxes.any fun q =>
      box64_32_nonEmpty st.tnumVal st.tnumMask p.1 p.2 q.1 q.2

theorem reg5DNonEmpty_iff (st : RegState5D) (hwf : st.WellFormed) :
    reg5DNonEmpty st = true ↔ ∃ x, st.Contains x := by
  have hpos32 : 0 < POW32 := by decide
  have ⟨htwf, humax, hu32max, hs64lo, hs64hi, hs32lo, hs32hi⟩ := hwf
  unfold reg5DNonEmpty
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨p, hAB_mem, q, hab_mem, hbox⟩
    have hB_le : p.2 ≤ st.umax := intersectIntervalList_snd_le _ _ _ hAB_mem
    have hb_le : q.2 ≤ st.u32Max := intersectIntervalList_snd_le _ _ _ hab_mem
    have ⟨x, hmx, hAx, hxB, hal, hlb⟩ :=
      (box64_32_nonEmpty_iff st.tnumVal st.tnumMask p.1 p.2 q.1 q.2 htwf
        (Nat.lt_of_le_of_lt hB_le humax) (Nat.lt_of_le_of_lt hb_le hu32max)).mp hbox
    have h64 := (intersectIntervalList_iff st.umin st.umax (splitSignedToUnsigned 64 st.smin st.smax) x).mpr
      ⟨p, hAB_mem, hAx, hxB⟩
    have h32 := (intersectIntervalList_iff st.u32Min st.u32Max (splitSignedToUnsigned 32 st.s32Min st.s32Max) (x % POW32)).mpr
      ⟨q, hab_mem, hal, hlb⟩
    have hs64 := (splitSignedToUnsigned_iff 64 (by decide) st.smin st.smax hs64lo hs64hi x hmx.1).mpr h64.2.2
    have hs32 := (splitSignedToUnsigned_iff 32 (by decide) st.s32Min st.s32Max hs32lo hs32hi (x % POW32) (Nat.mod_lt x hpos32)).mpr h32.2.2
    exact ⟨x, hmx, h64.1, h64.2.1, hs64.1, hs64.2, h32.1, h32.2.1, hs32.1, hs32.2⟩
  · rintro ⟨x, hmx, hu1, hu2, hs1, hs2, hl1, hl2, hsl1, hsl2⟩
    have hp64 := (splitSignedToUnsigned_iff 64 (by decide) st.smin st.smax hs64lo hs64hi x hmx.1).mp ⟨hs1, hs2⟩
    have hp32 := (splitSignedToUnsigned_iff 32 (by decide) st.s32Min st.s32Max hs32lo hs32hi (x % POW32) (Nat.mod_lt x hpos32)).mp ⟨hsl1, hsl2⟩
    have ⟨p, hAB_mem, hAx, hxB⟩ :=
      (intersectIntervalList_iff st.umin st.umax (splitSignedToUnsigned 64 st.smin st.smax) x).mp ⟨hu1, hu2, hp64⟩
    have ⟨q, hab_mem, hal, hlb⟩ :=
      (intersectIntervalList_iff st.u32Min st.u32Max (splitSignedToUnsigned 32 st.s32Min st.s32Max) (x % POW32)).mp ⟨hl1, hl2, hp32⟩
    have hB_le : p.2 ≤ st.umax := intersectIntervalList_snd_le _ _ _ hAB_mem
    have hb_le : q.2 ≤ st.u32Max := intersectIntervalList_snd_le _ _ _ hab_mem
    have hbox := (box64_32_nonEmpty_iff st.tnumVal st.tnumMask p.1 p.2 q.1 q.2 htwf
      (Nat.lt_of_le_of_lt hB_le humax) (Nat.lt_of_le_of_lt hb_le hu32max)).mpr
      ⟨x, hmx, hAx, hxB, hal, hlb⟩
    exact ⟨p, hAB_mem, q, hab_mem, hbox⟩

/-- CVE-2020-8835 Cure: Certified `hi32`-equality guarded 64→32 unsigned interval projection. -/
theorem proj64to32_sound (lo hi x : Nat)
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hsame : lo / POW32 = hi / POW32) :
    lo % POW32 ≤ x % POW32 ∧ x % POW32 ≤ hi % POW32 := by
  have h1 : lo / POW32 ≤ x / POW32 := Nat.div_le_div_right hlo
  have h2 : x / POW32 ≤ hi / POW32 := Nat.div_le_div_right hhi
  have hdiv : x / POW32 = hi / POW32 := by omega
  have hlo_eq : POW32 * (hi / POW32) + lo % POW32 = lo := by
    rw [← hsame]; exact Nat.div_add_mod lo POW32
  have hhi_eq : POW32 * (hi / POW32) + hi % POW32 = hi := Nat.div_add_mod hi POW32
  have hx_eq  : POW32 * (hi / POW32) + x % POW32  = x  := by
    rw [← hdiv]; exact Nat.div_add_mod x POW32
  omega

/-- Concrete 64-bit / 32-bit Wrap-Gap Joint Emptiness Theorem:
    `u64 ∈ [5, 2^32 + 2]` and `u32 ∈ [3, 4]` are individually non-empty, yet NO 64-bit `x` satisfies both! -/
theorem wrap_gap_jointly_empty :
    ∀ x : Nat, ¬(5 ≤ x ∧ x ≤ POW32 + 2 ∧ 3 ≤ x % POW32 ∧ x % POW32 ≤ 4) := by
  intro x ⟨h1, h2, h3, h4⟩
  have h32 : POW32 = 4294967296 := rfl
  rw [h32] at h2 h3 h4
  omega

end BPFCert.T2
