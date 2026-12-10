import DotProductSet.Farey
import Mathlib.Data.Fintype.BigOperators

/-!
# Rational directions in dimension `m + 2`

A direction is the rational vector `(1, z, p₂/q, …, p_{m+1}/q)`, where `z` is a
one-dimensional Farey fraction and `q = z.den` is its reduced denominator. Because
the first slope coordinate determines `q`, distinct parameters give distinct
directions without any further coprimality argument. Only fractions with
`q > Q/8` are used, so that every remaining coordinate has many numerators.

The three facts used later are
* a lower count `u^(m+1) Q^(m+2) / (32·16^m)`, from the one-dimensional count,
* the `ℓ^∞` separation `1/Q²` of distinct directions,
* the local count `(1 + Q² w)(1 + Q w)^m` in a cube of side `w` (a line term
  and an area term, with no extra multiplicity).
-/

open Finset

namespace DotProductSet

section Directions

variable (m : ℕ)

/-- The rational direction attached to a first slope `z` and integer numerators. -/
def dirVec (z : ℚ) (p : Fin (m + 2) → ℕ) : Fin (m + 2) → ℚ :=
  fun i => if i = 0 then 1 else if i = 1 then z else (p i : ℚ) / z.den

/-- Admissible numerators; coordinates `0` and `1` carry the dummy value `0`. -/
noncomputable def numChoices (a b : Fin (m + 2) → ℝ) (q : ℕ) (i : Fin (m + 2)) :
    Finset ℕ :=
  if i = 0 ∨ i = 1 then {0} else slopeNumerators (a i) (b i) q

/-- Farey fractions in `[a, b]` with denominator in `(Q/8, Q]`. -/
noncomputable def bigFarey (Q : ℕ) (a b : ℝ) : Finset ℚ :=
  fareySlopes Q a b \ fareySlopes (Q / 8) a b

/-- The finite set of rational directions in the window `∏ [a i, b i]`. -/
noncomputable def dirs (Q : ℕ) (a b : Fin (m + 2) → ℝ) : Finset (Fin (m + 2) → ℚ) :=
  (bigFarey Q (a 1) (b 1)).biUnion fun z =>
    (Fintype.piFinset (numChoices m a b z.den)).image (dirVec m z)

end Directions

variable {m : ℕ}

theorem nat_spacing {i j : ℕ} (hij : i ≠ j) : 1 ≤ |(i : ℝ) - (j : ℝ)| := by
  have hi : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)| := by
    have he : (i : ℤ) ≠ (j : ℤ) := by exact_mod_cast hij
    have ha := abs_pos.mpr (sub_ne_zero.mpr he)
    omega
  exact_mod_cast hi

theorem one_ne_zero' : (1 : Fin (m + 2)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp at this

@[simp] theorem dirVec_zero (z : ℚ) (p : Fin (m + 2) → ℕ) : dirVec m z p 0 = 1 := by
  simp [dirVec]

@[simp] theorem dirVec_one (z : ℚ) (p : Fin (m + 2) → ℕ) : dirVec m z p 1 = z := by
  simp [dirVec, one_ne_zero']

theorem dirVec_other (z : ℚ) (p : Fin (m + 2) → ℕ) {i : Fin (m + 2)}
    (h0 : i ≠ 0) (h1 : i ≠ 1) : dirVec m z p i = (p i : ℚ) / z.den := by
  simp [dirVec, h0, h1]

theorem numChoices_special (a b : Fin (m + 2) → ℝ) (q : ℕ) {i : Fin (m + 2)}
    (hi : i = 0 ∨ i = 1) : numChoices m a b q i = {0} := by
  simp [numChoices, hi]

theorem numChoices_other (a b : Fin (m + 2) → ℝ) (q : ℕ) {i : Fin (m + 2)}
    (h0 : i ≠ 0) (h1 : i ≠ 1) : numChoices m a b q i = slopeNumerators (a i) (b i) q := by
  simp [numChoices, h0, h1]

theorem mem_dirs {Q : ℕ} {a b : Fin (m + 2) → ℝ} {ζ : Fin (m + 2) → ℚ} :
    ζ ∈ dirs m Q a b ↔ ∃ z ∈ bigFarey Q (a 1) (b 1),
      ∃ p ∈ Fintype.piFinset (numChoices m a b z.den), dirVec m z p = ζ := by
  simp [dirs]

/-! ### Denominators of Farey fractions -/

theorem den_le_of_mem_fareySlopes {Q : ℕ} {a b : ℝ} {z : ℚ}
    (hz : z ∈ fareySlopes Q a b) : z.den ≤ Q := by
  obtain ⟨_, _, p, q, _, hq, hqQ, rfl⟩ := mem_fareySlopes.mp hz
  have h : ((Rat.divInt (p : ℤ) (q : ℤ)).den : ℤ) ∣ (q : ℤ) := Rat.den_dvd p q
  rw [Rat.divInt_eq_div] at h
  push_cast at h
  have h' : ((p : ℚ) / q).den ∣ q := by exact_mod_cast h
  exact (Nat.le_of_dvd (by omega) h').trans hqQ

theorem rat_nonneg_of_real {z : ℚ} {a : ℝ} (ha : 0 ≤ a) (hz : a ≤ (z : ℝ)) : 0 ≤ z := by
  exact_mod_cast ha.trans hz

theorem num_toNat_cast {z : ℚ} (hz : 0 ≤ z) : ((z.num.toNat : ℕ) : ℚ) = z.num := by
  have h := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hz)
  rw [← Int.cast_natCast, h]

theorem num_toNat_le {z : ℚ} (hz : 0 ≤ z) (hz2 : z ≤ 2) : z.num.toNat ≤ 2 * z.den := by
  have hnum : (z.num : ℚ) = z * z.den := (Rat.mul_den_eq_num z).symm
  have hden : (0 : ℚ) ≤ z.den := by positivity
  have hle : ((z.num.toNat : ℕ) : ℚ) ≤ 2 * z.den := by
    rw [num_toNat_cast hz, hnum]
    nlinarith
  exact_mod_cast hle

theorem div_num_den {z : ℚ} (hz : 0 ≤ z) : ((z.num.toNat : ℕ) : ℚ) / z.den = z := by
  rw [num_toNat_cast hz]
  exact Rat.num_div_den z

/-- A Farey fraction with a small reduced denominator lies in the smaller Farey set. -/
theorem mem_fareySlopes_of_den_le {Q Q' : ℕ} {a b : ℝ} {z : ℚ}
    (ha : 0 ≤ a) (hb : b ≤ 2) (hz : z ∈ fareySlopes Q a b) (hd : z.den ≤ Q') :
    z ∈ fareySlopes Q' a b := by
  obtain ⟨hza, hzb, -⟩ := mem_fareySlopes.mp hz
  have hz0 : 0 ≤ z := rat_nonneg_of_real ha hza
  have hz2 : z ≤ 2 := by exact_mod_cast hzb.trans hb
  apply mem_fareySlopes.mpr
  refine ⟨hza, hzb, z.num.toNat, z.den, ?_, z.den_pos, hd, (div_num_den hz0).symm⟩
  exact (num_toNat_le hz0 hz2).trans (Nat.mul_le_mul_left 2 hd)

theorem den_gt_of_mem_bigFarey {Q : ℕ} {a b : ℝ} {z : ℚ}
    (ha : 0 ≤ a) (hb : b ≤ 2) (hz : z ∈ bigFarey Q a b) : Q / 8 < z.den := by
  obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz
  by_contra h
  exact hz2 (mem_fareySlopes_of_den_le ha hb hz1 (by omega))

/-- A crude upper bound for any Farey set: at most the number of lattice pairs. -/
theorem fareySlopes_card_le_pairs {Q : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((fareySlopes Q a b).card : ℝ) ≤ (b - a) / 2 * (Q : ℝ) * (Q + 1) + Q := by
  classical
  have hsub : fareySlopes Q a b ⊆
      (slopePairs Q a b).image (fun pq : Σ _ : ℕ, ℕ => (pq.2 : ℚ) / pq.1) := by
    intro z hz
    obtain ⟨hza, hzb, p, q, hp, hq, hqQ, rfl⟩ := mem_fareySlopes.mp hz
    apply Finset.mem_image.mpr
    refine ⟨⟨q, p⟩, ?_, rfl⟩
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hq, hqQ⟩, ?_⟩
    have hqr : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    apply (mem_slopeNumerators ha (ha.trans hab)).mpr
    push_cast at hza hzb
    constructor
    · exact (le_div_iff₀ hqr).mp hza
    · exact (div_le_iff₀ hqr).mp hzb
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := slopePairs Q a b)
    (f := fun pq : Σ _ : ℕ, ℕ => (pq.2 : ℚ) / pq.1)
  have h3 := (slopePairs_card_bounds ha hab Q).2
  have h4 : ((fareySlopes Q a b).card : ℝ) ≤ ((slopePairs Q a b).card : ℝ) := by
    exact_mod_cast h1.trans h2
  linarith

/-- The large-denominator Farey set is still of full size. -/
theorem bigFarey_card_lower {Q : ℕ} {a b : ℝ}
    (hQ : 1 ≤ Q) (h8 : 8 ∣ Q) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2)
    (hu : b - a ≤ 1) (hlarge : 24 * (1 + Real.log Q) ≤ (b - a) * Q) :
    (b - a) * (Q : ℝ) ^ 2 / 32 ≤ ((bigFarey Q a b).card : ℝ) := by
  classical
  have hbig := fareySlopes_card_lower hQ ha hab hb hu hlarge
  have hsmall := fareySlopes_card_le_pairs (Q := Q / 8) ha hab
  have hsplit : (fareySlopes Q a b).card ≤
      (bigFarey Q a b).card + (fareySlopes (Q / 8) a b).card :=
    Finset.card_le_card_sdiff_add_card
  have hsplit' : ((fareySlopes Q a b).card : ℝ) ≤
      ((bigFarey Q a b).card : ℝ) + ((fareySlopes (Q / 8) a b).card : ℝ) := by
    exact_mod_cast hsplit
  have hQ8 : ((Q / 8 : ℕ) : ℝ) = (Q : ℝ) / 8 := by
    rw [Nat.cast_div h8 (by norm_num)]
    norm_num
  rw [hQ8] at hsmall
  have hlog : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have huQ : 24 ≤ (b - a) * Q := by linarith
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hu0 : 0 ≤ b - a := sub_nonneg.mpr hab
  nlinarith [mul_le_mul_of_nonneg_right huQ hQr.le]

/-! ### The direction set -/

theorem dirVec_injOn (a b : Fin (m + 2) → ℝ) (z : ℚ) :
    Set.InjOn (dirVec m z) (Fintype.piFinset (numChoices m a b z.den) : Set _) := by
  intro p hp p' hp' he
  funext i
  by_cases hi : i = 0 ∨ i = 1
  · have h1 := Fintype.mem_piFinset.mp hp i
    have h2 := Fintype.mem_piFinset.mp hp' i
    rw [numChoices_special a b _ hi, Finset.mem_singleton] at h1 h2
    rw [h1, h2]
  · push Not at hi
    have h := congrFun he i
    rw [dirVec_other z p hi.1 hi.2, dirVec_other z p' hi.1 hi.2] at h
    have hd : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_pos.ne'
    have : (p i : ℚ) = p' i := by
      field_simp at h
      exact h
    exact_mod_cast this

theorem dirs_card (Q : ℕ) (a b : Fin (m + 2) → ℝ) :
    (dirs m Q a b).card =
      ∑ z ∈ bigFarey Q (a 1) (b 1), ∏ i, (numChoices m a b z.den i).card := by
  classical
  rw [dirs, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro z _
    rw [Finset.card_image_of_injOn (dirVec_injOn a b z), Fintype.card_piFinset]
  · intro z _ z' _ hzz'
    apply Finset.disjoint_left.mpr
    intro ζ h1 h2
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨p', -, he⟩ := Finset.mem_image.mp h2
    have := congrFun he 1
    simp only [dirVec_one] at this
    exact hzz' this.symm

/-- Product over all coordinates whose first two factors are one. -/
theorem prod_fin_ge {f : Fin (m + 2) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h0 : f 0 = 1) (h1 : f 1 = 1)
    (hrest : ∀ i : Fin (m + 2), i ≠ 0 → i ≠ 1 → L ≤ f i) :
    L ^ m ≤ ∏ i, f i := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h1' : f (Fin.succ 0) = 1 := by simpa using h1
  rw [h0, h1', one_mul, one_mul]
  have : ∏ _i : Fin m, L ≤ ∏ i : Fin m, f i.succ.succ := by
    apply Finset.prod_le_prod₀ (fun _ _ => hL)
    intro i _
    apply hrest
    · exact Fin.succ_ne_zero _
    · intro h
      have := congrArg Fin.val h
      simp at this
  simpa using this

/-- The quantitative lower count of directions. -/
theorem dirs_card_lower {Q : ℕ} {a b : Fin (m + 2) → ℝ} {u : ℝ}
    (hQ : 1 ≤ Q) (h8 : 8 ∣ Q)
    (ha : ∀ i, i ≠ 0 → 0 ≤ a i) (hb : ∀ i, i ≠ 0 → b i ≤ 2)
    (hu : ∀ i, i ≠ 0 → b i - a i = u) (hu1 : u ≤ 1)
    (hlarge : 24 * (1 + Real.log Q) ≤ u * Q) :
    u * (Q : ℝ) ^ 2 / 32 * (u * Q / 16) ^ m ≤ ((dirs m Q a b).card : ℝ) := by
  classical
  have h10 : (1 : Fin (m + 2)) ≠ 0 := one_ne_zero'
  have hu0 : 0 ≤ u := by
    have := hu 1 h10
    have hlog : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
    have hQr : 0 < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
    by_contra hneg
    push Not at hneg
    nlinarith
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hlog : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have huQ : 24 ≤ u * Q := by linarith
  have hab1 : a 1 ≤ b 1 := by linarith [hu 1 h10]
  have hF := bigFarey_card_lower hQ h8 (ha 1 h10) hab1 (hb 1 h10)
    (by rw [hu 1 h10]; exact hu1) (by rw [hu 1 h10]; exact hlarge)
  rw [hu 1 h10] at hF
  have hL : 0 ≤ u * Q / 16 := by positivity
  have hfib : ∀ z ∈ bigFarey Q (a 1) (b 1),
      (u * Q / 16) ^ m ≤ ((∏ i, (numChoices m a b z.den i).card : ℕ) : ℝ) := by
    intro z hz
    have hd := den_gt_of_mem_bigFarey (ha 1 h10) (hb 1 h10) hz
    have hdr : (Q : ℝ) / 8 ≤ z.den := by
      have h' : Q / 8 + 1 ≤ z.den := hd
      have hq8 : (8 : ℝ) * ((Q / 8 : ℕ) : ℝ) = Q := by
        exact_mod_cast Nat.mul_div_cancel' h8
      have : ((Q / 8 : ℕ) : ℝ) + 1 ≤ z.den := by exact_mod_cast h'
      linarith
    push_cast
    apply prod_fin_ge hL
    · rw [numChoices_special a b _ (Or.inl rfl)]; simp
    · rw [numChoices_special a b _ (Or.inr rfl)]; simp
    · intro i hi0 hi1
      rw [numChoices_other a b _ hi0 hi1]
      have hab : a i ≤ b i := by linarith [hu i hi0]
      have hc := (slopeNumerators_card_bounds (ha i hi0) hab z.den).1
      rw [hu i hi0] at hc
      have : u * (Q / 8) ≤ u * z.den := mul_le_mul_of_nonneg_left hdr hu0
      nlinarith
  rw [dirs_card]
  push_cast
  calc
    u * (Q : ℝ) ^ 2 / 32 * (u * Q / 16) ^ m
        ≤ ((bigFarey Q (a 1) (b 1)).card : ℝ) * (u * Q / 16) ^ m :=
      mul_le_mul_of_nonneg_right hF (pow_nonneg hL _)
    _ = ∑ _z ∈ bigFarey Q (a 1) (b 1), (u * Q / 16) ^ m := by simp
    _ ≤ ∑ z ∈ bigFarey Q (a 1) (b 1), ∏ i, ((numChoices m a b z.den i).card : ℝ) := by
      apply Finset.sum_le_sum
      intro z hz
      exact_mod_cast hfib z hz

/-- Coordinates of a direction lie in the window. -/
theorem dirs_window {Q : ℕ} {a b : Fin (m + 2) → ℝ}
    (ha : ∀ i, i ≠ 0 → 0 ≤ a i) (hab : ∀ i, i ≠ 0 → a i ≤ b i)
    {ζ : Fin (m + 2) → ℚ} (hζ : ζ ∈ dirs m Q a b) :
    ζ 0 = 1 ∧ ∀ i, i ≠ 0 → a i ≤ (ζ i : ℝ) ∧ (ζ i : ℝ) ≤ b i := by
  obtain ⟨z, hz, p, hp, rfl⟩ := mem_dirs.mp hζ
  refine ⟨dirVec_zero z p, ?_⟩
  intro i hi0
  by_cases hi1 : i = 1
  · subst hi1
    rw [dirVec_one]
    obtain ⟨hza, hzb, -⟩ := mem_fareySlopes.mp (Finset.mem_sdiff.mp hz).1
    exact ⟨hza, hzb⟩
  · rw [dirVec_other z p hi0 hi1]
    have hpi := Fintype.mem_piFinset.mp hp i
    rw [numChoices_other a b _ hi0 hi1] at hpi
    obtain ⟨h1, h2⟩ := (mem_slopeNumerators (ha i hi0) ((ha i hi0).trans (hab i hi0))).mp hpi
    have hq : 0 < (z.den : ℝ) := by exact_mod_cast z.den_pos
    push_cast
    exact ⟨(le_div_iff₀ hq).mpr h1, (div_le_iff₀ hq).mpr h2⟩

/-- Integer form of a direction with common denominator `q ≤ Q`. -/
theorem dirs_integer {Q : ℕ} {a b : Fin (m + 2) → ℝ}
    (ha : ∀ i, i ≠ 0 → 0 ≤ a i) (hb : ∀ i, i ≠ 0 → b i ≤ 2)
    (hab : ∀ i, i ≠ 0 → a i ≤ b i)
    {ζ : Fin (m + 2) → ℚ} (hζ : ζ ∈ dirs m Q a b) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∃ P : Fin (m + 2) → ℕ,
      P 0 = q ∧ (∀ i, P i ≤ 2 * Q) ∧ ∀ i, (ζ i : ℝ) = (P i : ℝ) / q := by
  obtain ⟨z, hz, p, hp, rfl⟩ := mem_dirs.mp hζ
  have h10 : (1 : Fin (m + 2)) ≠ 0 := one_ne_zero'
  have hzF := (Finset.mem_sdiff.mp hz).1
  have hdQ := den_le_of_mem_fareySlopes hzF
  obtain ⟨hza, hzb, -⟩ := mem_fareySlopes.mp hzF
  have hz0 : 0 ≤ z := rat_nonneg_of_real (ha 1 h10) hza
  have hz2 : z ≤ 2 := by exact_mod_cast hzb.trans (hb 1 h10)
  have hqpos : 0 < (z.den : ℝ) := by exact_mod_cast z.den_pos
  refine ⟨z.den, z.den_pos, hdQ,
    fun i => if i = 0 then z.den else if i = 1 then z.num.toNat else p i, by simp, ?_, ?_⟩
  · intro i
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte]; omega
    by_cases hi1 : i = 1
    · simp only [hi1, h10, ↓reduceIte]
      exact (num_toNat_le hz0 hz2).trans (by omega)
    · simp only [hi0, hi1, ↓reduceIte]
      have hpi := Fintype.mem_piFinset.mp hp i
      rw [numChoices_other a b _ hi0 hi1] at hpi
      obtain ⟨-, h2⟩ := (mem_slopeNumerators (ha i hi0) ((ha i hi0).trans (hab i hi0))).mp hpi
      have h2' : (p i : ℝ) ≤ 2 * z.den := h2.trans
        (mul_le_mul_of_nonneg_right (hb i hi0) hqpos.le)
      have : p i ≤ 2 * z.den := by exact_mod_cast h2'
      omega
  · intro i
    by_cases hi0 : i = 0
    · subst hi0
      simp [hqpos.ne']
    by_cases hi1 : i = 1
    · subst hi1
      simp only [dirVec_one, h10, ↓reduceIte]
      have h := congrArg (fun r : ℚ => (r : ℝ)) (div_num_den hz0)
      push_cast at h
      exact h.symm
    · rw [dirVec_other z p hi0 hi1]
      simp only [hi0, hi1, ↓reduceIte]
      push_cast
      rfl

/-- Distinct directions are `1/Q²`-separated in some coordinate. -/
theorem dirs_separated {Q : ℕ} (hQ : 1 ≤ Q) {a b : Fin (m + 2) → ℝ}
    {ζ ζ' : Fin (m + 2) → ℚ} (hζ : ζ ∈ dirs m Q a b) (hζ' : ζ' ∈ dirs m Q a b)
    (hne : ζ ≠ ζ') : ∃ i, 1 / (Q : ℝ) ^ 2 ≤ |(ζ i : ℝ) - ζ' i| := by
  obtain ⟨z, hz, p, hp, rfl⟩ := mem_dirs.mp hζ
  obtain ⟨z', hz', p', hp', rfl⟩ := mem_dirs.mp hζ'
  by_cases hzz : z = z'
  · subst hzz
    have hpp : ∃ i, i ≠ 0 ∧ i ≠ 1 ∧ p i ≠ p' i := by
      by_contra h
      push Not at h
      apply hne
      funext i
      by_cases hi0 : i = 0
      · subst hi0; simp
      by_cases hi1 : i = 1
      · subst hi1; simp
      · rw [dirVec_other z p hi0 hi1, dirVec_other z p' hi0 hi1, h i hi0 hi1]
    obtain ⟨i, hi0, hi1, hpi⟩ := hpp
    refine ⟨i, ?_⟩
    rw [dirVec_other z p hi0 hi1, dirVec_other z p' hi0 hi1]
    have hdQ := den_le_of_mem_fareySlopes (Finset.mem_sdiff.mp hz).1
    have hq : 0 < (z.den : ℝ) := by exact_mod_cast z.den_pos
    have hqQ : (z.den : ℝ) ≤ Q := by exact_mod_cast hdQ
    have hQr : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
    have hsp := nat_spacing hpi
    push_cast
    rw [show (p i : ℝ) / z.den - (p' i : ℝ) / z.den = ((p i : ℝ) - p' i) / z.den by ring,
      abs_div, abs_of_pos hq]
    rw [div_le_div_iff₀ (by positivity) hq]
    nlinarith
  · refine ⟨1, ?_⟩
    simp only [dirVec_one]
    exact fareySlopes_separation (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz').1 hzz

/-- The local count of directions in a cube: a line term times an area term. -/
theorem dirs_local_count {Q : ℕ} (hQ : 1 ≤ Q) {a b : Fin (m + 2) → ℝ}
    (c : Fin (m + 2) → ℝ) {w : ℝ} (hw : 0 ≤ w) (hc : ∀ i, i ≠ 0 → 0 ≤ c i) :
    (((dirs m Q a b).filter (fun ζ => ∀ i, i ≠ 0 →
        c i ≤ (ζ i : ℝ) ∧ (ζ i : ℝ) ≤ c i + w)).card : ℝ) ≤
      (1 + (Q : ℝ) ^ 2 * w) * (1 + Q * w) ^ m := by
  classical
  have h10 : (1 : Fin (m + 2)) ≠ 0 := one_ne_zero'
  set S := (dirs m Q a b).filter (fun ζ => ∀ i, i ≠ 0 →
      c i ≤ (ζ i : ℝ) ∧ (ζ i : ℝ) ≤ c i + w) with hS
  let T := (fareySlopes Q (a 1) (b 1)).filter
    (fun z : ℚ => c 1 ≤ (z : ℝ) ∧ (z : ℝ) ≤ c 1 + w)
  have hT : (T.card : ℝ) ≤ 1 + (Q : ℝ) ^ 2 * w := by
    have h := fareySlopes_local_count (by omega : 0 < Q) (a 1) (b 1) (c 1) (c 1 + w)
      (by linarith)
    simpa using h
  have hmaps : ∀ ζ ∈ S, ζ 1 ∈ T := by
    intro ζ hζ
    obtain ⟨hζd, hζc⟩ := Finset.mem_filter.mp hζ
    obtain ⟨z, hz, p, hp, rfl⟩ := mem_dirs.mp hζd
    apply Finset.mem_filter.mpr
    rw [dirVec_one]
    refine ⟨(Finset.mem_sdiff.mp hz).1, ?_⟩
    have := hζc 1 h10
    simpa using this
  have hfib : ∀ z ∈ T, (((S.filter (fun ζ => ζ 1 = z)).card : ℕ) : ℝ) ≤ (1 + Q * w) ^ m := by
    intro z hzT
    have hdQ := den_le_of_mem_fareySlopes (Finset.mem_filter.mp hzT).1
    let W : Fin (m + 2) → Finset ℕ := fun i =>
      if i = 0 ∨ i = 1 then {0} else slopeNumerators (c i) (c i + w) z.den
    have hsub : S.filter (fun ζ => ζ 1 = z) ⊆ (Fintype.piFinset W).image (dirVec m z) := by
      intro ζ hζ
      obtain ⟨hζS, hζ1⟩ := Finset.mem_filter.mp hζ
      obtain ⟨hζd, hζc⟩ := Finset.mem_filter.mp hζS
      obtain ⟨z0, hz0, p, hp, rfl⟩ := mem_dirs.mp hζd
      rw [dirVec_one] at hζ1
      subst hζ1
      apply Finset.mem_image.mpr
      refine ⟨fun i => if i = 0 ∨ i = 1 then 0 else p i, ?_, ?_⟩
      · apply Fintype.mem_piFinset.mpr
        intro i
        by_cases hi : i = 0 ∨ i = 1
        · simp [W, hi]
        · push Not at hi
          simp only [W, hi.1, hi.2, or_self, ↓reduceIte]
          have hq : 0 < (z0.den : ℝ) := by exact_mod_cast z0.den_pos
          have hci := hζc i hi.1
          rw [dirVec_other z0 p hi.1 hi.2] at hci
          push_cast at hci
          apply (mem_slopeNumerators (hc i hi.1) ((hc i hi.1).trans (by linarith))).mpr
          exact ⟨(le_div_iff₀ hq).mp hci.1, (div_le_iff₀ hq).mp hci.2⟩
      · funext i
        by_cases hi0 : i = 0
        · subst hi0; simp
        by_cases hi1 : i = 1
        · subst hi1; simp
        · rw [dirVec_other z0 _ hi0 hi1, dirVec_other z0 p hi0 hi1]
          simp [hi0, hi1]
    have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Fintype.card_piFinset] at hcard
    have hcard' : (((S.filter (fun ζ => ζ 1 = z)).card : ℕ) : ℝ) ≤
        ∏ i, ((W i).card : ℝ) := by exact_mod_cast hcard
    refine hcard'.trans ?_
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hW0 : (W 0).card = 1 := by simp [W]
    have hW1 : (W (Fin.succ 0)).card = 1 := by
      have : (Fin.succ 0 : Fin (m + 2)) = 1 := rfl
      simp [W, this]
    rw [hW0, hW1]
    simp only [Nat.cast_one, one_mul]
    have : ∏ i : Fin m, ((W i.succ.succ).card : ℝ) ≤ ∏ _i : Fin m, (1 + Q * w) := by
      apply Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      intro i _
      have hi0 : (i.succ.succ : Fin (m + 2)) ≠ 0 := Fin.succ_ne_zero _
      have hi1 : (i.succ.succ : Fin (m + 2)) ≠ 1 := by
        intro h
        have := congrArg Fin.val h
        simp at this
      simp only [W, hi0, hi1, or_self, ↓reduceIte]
      have hb := (slopeNumerators_card_bounds (hc _ hi0) (by linarith : c _ ≤ c _ + w) z.den).2
      have hdQr : (z.den : ℝ) ≤ Q := by exact_mod_cast hdQ
      have : (c (i.succ.succ) + w - c (i.succ.succ)) * z.den ≤ Q * w := by
        rw [show c (i.succ.succ) + w - c (i.succ.succ) = w by ring]
        nlinarith
      linarith
    simpa using this
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hsum]
  push_cast
  calc
    ∑ z ∈ T, (((S.filter (fun ζ => ζ 1 = z)).card : ℕ) : ℝ) ≤ ∑ _z ∈ T, (1 + Q * w) ^ m :=
      Finset.sum_le_sum hfib
    _ = (T.card : ℝ) * (1 + Q * w) ^ m := by simp
    _ ≤ (1 + (Q : ℝ) ^ 2 * w) * (1 + Q * w) ^ m :=
      mul_le_mul_of_nonneg_right hT (pow_nonneg (by positivity) _)

end DotProductSet
