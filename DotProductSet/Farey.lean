import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

namespace DotProductSet

open Finset

/-- All nonnegative rational numbers represented with denominator at most `Q`
and numerator at most `2Q`, restricted to a closed real interval. Duplicates
are removed by `Finset.image`; coprimality is therefore built into equality. -/
noncomputable def fareySlopes (Q : ℕ) (a b : ℝ) : Finset ℚ :=
  (((Finset.Icc 0 (2 * Q)).product (Finset.Icc 1 Q)).image
    (fun pq : ℕ × ℕ => (pq.1 : ℚ) / (pq.2 : ℚ))).filter
      (fun z => a ≤ (z : ℝ) ∧ (z : ℝ) ≤ b)

theorem mem_fareySlopes {Q : ℕ} {a b : ℝ} {z : ℚ} :
    z ∈ fareySlopes Q a b ↔
    a ≤ (z : ℝ) ∧ (z : ℝ) ≤ b ∧
      ∃ p q : ℕ, p ≤ 2 * Q ∧ 1 ≤ q ∧ q ≤ Q ∧ z = (p : ℚ) / q := by
  classical
  constructor
  · intro hz
    obtain ⟨hpq, hab⟩ := Finset.mem_filter.mp hz
    obtain ⟨⟨p, q⟩, hpq, he⟩ := Finset.mem_image.mp hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
    obtain ⟨_, hp⟩ := Finset.mem_Icc.mp hp
    obtain ⟨hq, hqQ⟩ := Finset.mem_Icc.mp hq
    exact ⟨hab.1, hab.2, p, q, hp, hq, hqQ, he.symm⟩
  · rintro ⟨ha, hb, p, q, hp, hq, hqQ, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨(p, q), ?_, rfl⟩, ha, hb⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hp⟩,
      Finset.mem_Icc.mpr ⟨hq, hqQ⟩⟩

/-- The determinant argument giving the Farey separation, without a
coprimality assumption on either displayed representation. -/
theorem fraction_separation {Q p q p' q' : ℕ}
    (hq : 1 ≤ q) (hqQ : q ≤ Q) (hq' : 1 ≤ q') (hqQ' : q' ≤ Q)
    (hne : (p : ℚ) / q ≠ (p' : ℚ) / q') :
    1 / (Q : ℝ) ^ 2 ≤ |(p : ℝ) / q - (p' : ℝ) / q'| := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hq'0 : (q' : ℝ) ≠ 0 := by exact_mod_cast (by omega : q' ≠ 0)
  have hQ : 0 < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hdet : (p * q' : ℤ) - (p' * q : ℤ) ≠ 0 := by
    intro he
    apply hne
    apply (div_eq_div_iff (by exact_mod_cast (by omega : q ≠ 0))
      (by exact_mod_cast (by omega : q' ≠ 0))).2
    exact_mod_cast (sub_eq_zero.mp he)
  have hdet1 : 1 ≤ |((p * q' : ℤ) - (p' * q : ℤ) : ℝ)| := by
    have hz : 1 ≤ ((p * q' : ℤ) - (p' * q : ℤ)).natAbs := by
      have := Int.natAbs_pos.mpr hdet
      omega
    have hz' : (1 : ℝ) ≤ (((p * q' : ℤ) - (p' * q : ℤ)).natAbs : ℝ) := by exact_mod_cast hz
    simpa only [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub] using hz'
  have hid : (p : ℝ) / q - (p' : ℝ) / q' =
      (((p * q' : ℤ) - (p' * q : ℤ) : ℝ)) / ((q : ℝ) * q') := by
    push_cast
    field_simp
    <;> ring
  rw [hid, abs_div, abs_mul, abs_of_pos (by positivity : 0 < (q : ℝ)),
    abs_of_pos (by positivity : 0 < (q' : ℝ))]
  have hden : (q : ℝ) * q' ≤ (Q : ℝ) ^ 2 := by
    have hqQreal : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have hqQ'real : (q' : ℝ) ≤ Q := by exact_mod_cast hqQ'
    nlinarith
  exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith)

theorem fareySlopes_separation {Q : ℕ} {a b : ℝ} {z z' : ℚ}
    (hz : z ∈ fareySlopes Q a b) (hz' : z' ∈ fareySlopes Q a b) (hne : z ≠ z') :
    1 / (Q : ℝ) ^ 2 ≤ |(z : ℝ) - (z' : ℝ)| := by
  obtain ⟨_, _, p, q, _, hq, hqQ, rfl⟩ := mem_fareySlopes.mp hz
  obtain ⟨_, _, p', q', _, hq', hqQ', rfl⟩ := mem_fareySlopes.mp hz'
  simpa using fraction_separation hq hqQ hq' hqQ' hne

/-- Elementary one-dimensional packing bound, proved by removing the least
point. This is used for both Farey slopes and arithmetic progressions. -/
theorem separated_card_le (s : Finset ℝ) {a b ε : ℝ}
    (hε : 0 < ε) (hab : a ≤ b)
    (hs : ∀ x ∈ s, a ≤ x ∧ x ≤ b)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε ≤ |x - y|) :
    (s.card : ℝ) ≤ 1 + (b - a) / ε := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s a with
  | h n ih =>
    by_cases hne : s.Nonempty
    · let m := s.min' hne
      have hm : m ∈ s := s.min'_mem hne
      have ham : a ≤ m := (hs m hm).1
      have hmb : m ≤ b := (hs m hm).2
      let t := s.erase m
      have hcard : t.card + 1 = s.card := by
        dsimp [t]
        exact s.card_erase_add_one hm
      have hlt : t.card < n := by omega
      have hsub : ∀ x ∈ t, x ∈ s := fun x hx => (Finset.mem_erase.mp hx).2
      have hlow : ∀ x ∈ t, m + ε ≤ x := by
        intro x hx
        have hxne : x ≠ m := (Finset.mem_erase.mp hx).1
        have hmx : m ≤ x := s.min'_le x (hsub x hx)
        have hh := hsep m hm x (hsub x hx) (Ne.symm hxne)
        rw [abs_of_nonpos (sub_nonpos.mpr hmx)] at hh
        linarith
      by_cases ht : t.Nonempty
      · obtain ⟨x, hx⟩ := ht
        have hab' : m + ε ≤ b := (hlow x hx).trans (hs x (hsub x hx)).2
        have hi := ih t.card hlt t (a := m + ε) hab'
          (fun x hx => ⟨hlow x hx, (hs x (hsub x hx)).2⟩)
          (fun x hx y hy hxy => hsep x (hsub x hx) y (hsub y hy) hxy) rfl
        have hc : (s.card : ℝ) = (t.card : ℝ) + 1 := by exact_mod_cast hcard.symm
        rw [← hn, hc]
        have hd : (b - (m + ε)) / ε = (b - m) / ε - 1 := by field_simp; ring
        rw [hd] at hi
        have hmdiv : (b - m) / ε ≤ (b - a) / ε :=
          div_le_div_of_nonneg_right (by linarith) hε.le
        linarith
      · have ht0 : t.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp ht)
        have hs1 : s.card = 1 := by omega
        rw [← hn, hs1]
        have : 0 ≤ (b - a) / ε := div_nonneg (sub_nonneg.mpr hab) hε.le
        norm_num
        linarith
    · have hs0 : s.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      rw [← hn, hs0]
      have : 0 ≤ (b - a) / ε := div_nonneg (sub_nonneg.mpr hab) hε.le
      norm_num
      linarith

/-- The local Farey count used in the ray-cloud mass estimate. -/
theorem fareySlopes_local_count {Q : ℕ} (hQ : 0 < Q)
    (a b c d : ℝ) (hcd : c ≤ d) :
    (((fareySlopes Q a b).filter (fun z : ℚ => c ≤ (z : ℝ) ∧ (z : ℝ) ≤ d)).card : ℝ)
      ≤ 1 + (Q : ℝ) ^ 2 * (d - c) := by
  classical
  let s := (fareySlopes Q a b).filter (fun z : ℚ => c ≤ (z : ℝ) ∧ (z : ℝ) ≤ d)
  let t : Finset ℝ := s.image (fun z : ℚ => (z : ℝ))
  have htcard : t.card = s.card := Finset.card_image_of_injective _ Rat.cast_injective
  have hi := separated_card_le t (a := c) (b := d) (ε := 1 / (Q : ℝ) ^ 2)
    (by positivity) hcd
    (by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hz).2)
    (by
      intro x hx y hy hxy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      exact fareySlopes_separation (Finset.mem_filter.mp hz).1
        (Finset.mem_filter.mp hw).1 (fun h => hxy (congrArg (fun z : ℚ => (z : ℝ)) h)))
  rw [htcard] at hi
  have he : (d - c) / (1 / (Q : ℝ) ^ 2) = (Q : ℝ) ^ 2 * (d - c) := by
    simp [div_div, mul_comm]
  simpa only [he] using hi

/-- Integer numerator candidates at a fixed positive denominator. -/
noncomputable def slopeNumerators (a b : ℝ) (q : ℕ) : Finset ℕ :=
  Finset.Icc ⌈a * q⌉₊ ⌊b * q⌋₊

/-- All numerator-denominator pairs before reducing fractions. -/
noncomputable def slopePairs (Q : ℕ) (a b : ℝ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 1 Q).sigma (slopeNumerators a b)

theorem mem_slopeNumerators {a b : ℝ} {q p : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    p ∈ slopeNumerators a b q ↔ a * (q : ℝ) ≤ p ∧ (p : ℝ) ≤ b * q := by
  simp only [slopeNumerators, Finset.mem_Icc, Nat.ceil_le,
    Nat.le_floor_iff (show 0 ≤ b * q from mul_nonneg hb (Nat.cast_nonneg q))]

theorem slopeNumerators_card_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (q : ℕ) :
    (b - a) * q - 1 ≤ ((slopeNumerators a b q).card : ℝ) ∧
    ((slopeNumerators a b q).card : ℝ) ≤ (b - a) * q + 1 := by
  have hx : 0 ≤ a * (q : ℝ) := mul_nonneg ha (Nat.cast_nonneg q)
  have hy : 0 ≤ b * (q : ℝ) := mul_nonneg (ha.trans hab) (Nat.cast_nonneg q)
  have hxy : a * (q : ℝ) ≤ b * q := mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg q)
  have hn : ⌈a * (q : ℝ)⌉₊ ≤ ⌊b * (q : ℝ)⌋₊ + 1 :=
    (Nat.ceil_mono hxy).trans (Nat.ceil_le_floor_add_one _)
  rw [slopeNumerators, Nat.card_Icc, Nat.cast_sub hn, Nat.cast_add, Nat.cast_one]
  have hxf := Nat.ceil_lt_add_one hx
  have hxc := Nat.le_ceil (a * (q : ℝ))
  have hyf := Nat.floor_le hy
  have hyc := Nat.lt_floor_add_one (b * (q : ℝ))
  constructor <;> nlinarith

/-- Sum of the denominator indices, in the form used by the lattice count. -/
theorem sum_Icc_natCast (Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, (q : ℝ)) = (Q : ℝ) * (Q + 1) / 2 := by
  induction Q with
  | zero => simp
  | succ Q ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ Q + 1), ih]
      push_cast
      ring

theorem slopePairs_card_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (Q : ℕ) :
    (b - a) / 2 * (Q : ℝ) * (Q + 1) - Q ≤ ((slopePairs Q a b).card : ℝ) ∧
    ((slopePairs Q a b).card : ℝ) ≤ (b - a) / 2 * (Q : ℝ) * (Q + 1) + Q := by
  rw [slopePairs, Finset.card_sigma, Nat.cast_sum]
  have hl := Finset.sum_le_sum (s := Finset.Icc 1 Q)
    (fun q _ => (slopeNumerators_card_bounds ha hab q).1)
  have hu := Finset.sum_le_sum (s := Finset.Icc 1 Q)
    (fun q _ => (slopeNumerators_card_bounds ha hab q).2)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
    Nat.add_sub_cancel, sum_Icc_natCast, Nat.cast_one, mul_one] at hl hu
  constructor <;> nlinarith

noncomputable def coprimeSlopePairs (Q : ℕ) (a b : ℝ) : Finset (Σ _ : ℕ, ℕ) :=
  (slopePairs Q a b).filter (fun pq => Nat.Coprime pq.2 pq.1)

noncomputable def divisibleSlopePairs (Q : ℕ) (a b : ℝ) (m : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (slopePairs Q a b).filter (fun pq => m ∣ pq.1 ∧ m ∣ pq.2)

/-- Every non-coprime pair is accounted for in the union over its gcd. -/
theorem slopePairs_card_le_coprime_add_divisible (Q : ℕ) (a b : ℝ) :
    (slopePairs Q a b).card ≤ (coprimeSlopePairs Q a b).card +
      ∑ m ∈ Finset.Icc 2 Q, (divisibleSlopePairs Q a b m).card := by
  classical
  let bad := (slopePairs Q a b).filter (fun pq => ¬ Nat.Coprime pq.2 pq.1)
  have hb : bad ⊆ (Finset.Icc 2 Q).biUnion (divisibleSlopePairs Q a b) := by
    intro pq hpq
    obtain ⟨hpq, hnot⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hq, hp⟩ := Finset.mem_sigma.mp hpq
    obtain ⟨hqpos, hqQ⟩ := Finset.mem_Icc.mp hq
    let m := Nat.gcd pq.2 pq.1
    have hmpos : 0 < m := Nat.gcd_pos_of_pos_right pq.2 (by omega)
    have hm1 : m ≠ 1 := hnot
    have hmQ : m ≤ Q := (Nat.gcd_le_right pq.2 (by omega)).trans hqQ
    apply Finset.mem_biUnion.mpr
    refine ⟨m, Finset.mem_Icc.mpr ⟨by omega, hmQ⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hpq, Nat.gcd_dvd_right _ _, Nat.gcd_dvd_left _ _⟩
  have hc : (coprimeSlopePairs Q a b).card + bad.card = (slopePairs Q a b).card := by
    exact Finset.card_filter_add_card_filter_not (s := slopePairs Q a b) _
  have hbu : ((Finset.Icc 2 Q).biUnion (divisibleSlopePairs Q a b)).card ≤
      ∑ m ∈ Finset.Icc 2 Q, (divisibleSlopePairs Q a b m).card := Finset.card_biUnion_le
  have hbcard := (Finset.card_le_card hb).trans hbu
  omega

/-- Dividing both coordinates by a common divisor is an injection into the
smaller lattice count. No multiplicity estimate is assumed. -/
theorem divisibleSlopePairs_card_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (Q m : ℕ) (hm : 0 < m) :
    (divisibleSlopePairs Q a b m).card ≤ (slopePairs (Q / m) a b).card := by
  classical
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun pq => ⟨pq.1 / m, pq.2 / m⟩
  apply Finset.card_le_card_of_injOn f
  · intro pq hpq
    obtain ⟨hpq, hmq, hmp⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hq, hp⟩ := Finset.mem_sigma.mp hpq
    obtain ⟨hqpos, hqQ⟩ := Finset.mem_Icc.mp hq
    have hmqeq : m * (pq.1 / m) = pq.1 := Nat.mul_div_cancel' hmq
    have hmpeq : m * (pq.2 / m) = pq.2 := Nat.mul_div_cancel' hmp
    apply Finset.mem_sigma.mpr
    constructor
    · apply Finset.mem_Icc.mpr
      exact ⟨by change 1 ≤ pq.1 / m; nlinarith, Nat.div_le_div_right hqQ⟩
    · apply (mem_slopeNumerators ha (ha.trans hab)).mpr
      obtain ⟨hp0, hp1⟩ := (mem_slopeNumerators ha (ha.trans hab)).mp hp
      have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
      have hqeq : (m : ℝ) * (pq.1 / m : ℕ) = pq.1 := by exact_mod_cast hmqeq
      have hpeq : (m : ℝ) * (pq.2 / m : ℕ) = pq.2 := by exact_mod_cast hmpeq
      constructor
      · apply (mul_le_mul_iff_right₀ hmr).mp
        change (m : ℝ) * (a * (pq.1 / m : ℕ)) ≤ (m : ℝ) * (pq.2 / m : ℕ)
        rw [hpeq, mul_left_comm, hqeq]
        exact hp0
      · apply (mul_le_mul_iff_right₀ hmr).mp
        change (m : ℝ) * (pq.2 / m : ℕ) ≤ (m : ℝ) * (b * (pq.1 / m : ℕ))
        rw [hpeq, mul_left_comm, hqeq]
        exact hp1
  · intro pq hpq pq' hpq' he
    obtain ⟨_, hmq, hmp⟩ := Finset.mem_filter.mp hpq
    obtain ⟨_, hmq', hmp'⟩ := Finset.mem_filter.mp hpq'
    have heq := congrArg Sigma.fst he
    have hep := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) he
    apply Sigma.ext
    · change pq.1 = pq'.1
      calc pq.1 = m * (pq.1 / m) := (Nat.mul_div_cancel' hmq).symm
           _ = m * (pq'.1 / m) := congrArg (fun k => m * k) heq
           _ = pq'.1 := Nat.mul_div_cancel' hmq'
    · apply heq_of_eq
      change pq.2 = pq'.2
      calc pq.2 = m * (pq.2 / m) := (Nat.mul_div_cancel' hmp).symm
           _ = m * (pq'.2 / m) := congrArg (fun k => m * k) hep
           _ = pq'.2 := Nat.mul_div_cancel' hmp'

/-- Reduced fractions are represented uniquely, so their cardinality is
exactly the number of coprime lattice pairs. -/
theorem slopePair_ratio_injOn (Q : ℕ) (a b : ℝ) :
    Set.InjOn (fun pq : Σ _ : ℕ, ℕ => (pq.2 : ℚ) / pq.1)
      (coprimeSlopePairs Q a b : Set (Σ _ : ℕ, ℕ)) := by
  intro pq hpq pq' hpq' he
  obtain ⟨hpq, hc⟩ := Finset.mem_filter.mp hpq
  obtain ⟨hpq', hc'⟩ := Finset.mem_filter.mp hpq'
  have hq : 0 < pq.1 := by have := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hpq).1).1; omega
  have hq' : 0 < pq'.1 := by have := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hpq').1).1; omega
  have hi := Rat.div_int_inj
    (a := (pq.2 : ℤ)) (b := (pq.1 : ℤ)) (c := (pq'.2 : ℤ)) (d := (pq'.1 : ℤ))
    (by exact_mod_cast hq) (by exact_mod_cast hq')
    (by simpa using hc) (by simpa using hc') (by simpa using he)
  have hqeq : pq.1 = pq'.1 := by exact_mod_cast hi.2
  have hpeq : pq.2 = pq'.2 := by exact_mod_cast hi.1
  cases pq; cases pq'
  simp_all

/-- The coprime lattice image is contained in the concrete Farey finset. -/
theorem coprimeSlopePairs_image_subset {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2) (Q : ℕ) :
    (coprimeSlopePairs Q a b).image (fun pq => (pq.2 : ℚ) / pq.1) ⊆ fareySlopes Q a b := by
  intro z hz
  obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hpq, _⟩ := Finset.mem_filter.mp hpq
  obtain ⟨hq, hp⟩ := Finset.mem_sigma.mp hpq
  obtain ⟨hqpos, hqQ⟩ := Finset.mem_Icc.mp hq
  obtain ⟨hp0, hp1⟩ := (mem_slopeNumerators ha (ha.trans hab)).mp hp
  have hqr : 0 < (pq.1 : ℝ) := by exact_mod_cast (by omega : 0 < pq.1)
  have hpQ : pq.2 ≤ 2 * Q := by
    have hqQr : (pq.1 : ℝ) ≤ Q := by exact_mod_cast hqQ
    have hp2q : (pq.2 : ℝ) ≤ 2 * pq.1 := hp1.trans (mul_le_mul_of_nonneg_right hb hqr.le)
    exact_mod_cast (by nlinarith : (pq.2 : ℝ) ≤ 2 * Q)
  apply mem_fareySlopes.mpr
  push_cast
  exact ⟨(le_div_iff₀ hqr).mpr hp0, (div_le_iff₀ hqr).mpr hp1,
    pq.2, pq.1, hpQ, hqpos, hqQ, rfl⟩

/-- The elementary telescoping bound replacing the infinite Basel sum. -/
theorem sum_inverse_square_le (Q : ℕ) :
    ∑ m ∈ Finset.Icc 2 Q, (1 / (m : ℝ) ^ 2) ≤ 3 / 4 := by
  have aux : ∀ k : ℕ, ∑ m ∈ Finset.Icc 2 (k + 2), (1 / (m : ℝ) ^ 2)
      ≤ 3 / 4 - 1 / (k + 2 : ℝ) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 2 + 1)]
      have hid : 1 / (k + 2 : ℝ) - 1 / (k + 3 : ℝ) =
          1 / ((k + 2 : ℝ) * (k + 3 : ℝ)) := by field_simp; ring
      have hstep : 1 / (k + 3 : ℝ) ^ 2 ≤ 1 / (k + 2 : ℝ) - 1 / (k + 3 : ℝ) := by
        rw [hid]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      norm_num [Nat.cast_add, Nat.cast_one, add_assoc] at ih ⊢
      simp only [one_div] at hstep
      linarith
  by_cases hQ : 2 ≤ Q
  · obtain ⟨k, rfl⟩ : ∃ k, Q = k + 2 := ⟨Q - 2, by omega⟩
    have hh := aux k
    have hp : 0 ≤ 1 / (k + 2 : ℝ) := by positivity
    linarith
  · have hQ1 : Q < 2 := by omega
    simp [Finset.Icc_eq_empty_of_lt hQ1]
    norm_num

/-- Removing the first harmonic term yields precisely `log Q`. -/
theorem sum_inverse_le_log {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ m ∈ Finset.Icc 2 Q, (1 / (m : ℝ)) ≤ Real.log Q := by
  have hh := harmonic_le_one_add_log Q
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  have he : ∑ m ∈ Finset.Icc 1 Q, (m : ℝ)⁻¹ =
      (∑ m ∈ Finset.Icc 2 Q, (m : ℝ)⁻¹) + 1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.left_mem_Icc.mpr hQ), Finset.Icc_erase_left]
    have hset : (Finset.Ioc 1 Q) = Finset.Icc 2 Q := by
      ext m
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    rw [hset]
    norm_num
  rw [he] at hh
  simpa only [one_div] using (show ∑ m ∈ Finset.Icc 2 Q, (m : ℝ)⁻¹ ≤ Real.log Q by linarith)

theorem divisibleSlopePairs_card_bound {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hu : b - a ≤ 1)
    (Q m : ℕ) (hm : 0 < m) :
    ((divisibleSlopePairs Q a b m).card : ℝ) ≤
      (b - a) / 2 * ((Q : ℝ) / m) ^ 2 + 3 / 2 * ((Q : ℝ) / m) := by
  have hc : ((divisibleSlopePairs Q a b m).card : ℝ) ≤
      ((slopePairs (Q / m) a b).card : ℝ) := by
    exact_mod_cast divisibleSlopePairs_card_le ha hab Q m hm
  have hupper := (slopePairs_card_bounds ha hab (Q / m)).2
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  have hX : (Q / m : ℕ) ≤ (Q : ℝ) / m := by
    apply (le_div_iff₀ hmr).mpr
    exact_mod_cast Nat.div_mul_le_self Q m
  have hX0 : 0 ≤ ((Q / m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hY0 : 0 ≤ (Q : ℝ) / m := by positivity
  have hu0 : 0 ≤ (b - a) / 2 := by linarith
  have hx2 : ((Q / m : ℕ) : ℝ) ^ 2 ≤ ((Q : ℝ) / m) ^ 2 := by nlinarith
  have hm2 := mul_le_mul_of_nonneg_left hx2 hu0
  have hm1 : ((b - a) / 2 + 1) * (Q / m : ℕ) ≤ (3 / 2 : ℝ) * ((Q : ℝ) / m) :=
    mul_le_mul (by linarith) hX hX0 (by norm_num)
  nlinarith

/-- The quantitative reduced-fraction count. All finite gcd multiplicities
are included; the only assumptions concern the interval and the scale. -/
theorem fareySlopes_card_lower {Q : ℕ} {a b : ℝ}
    (hQ : 1 ≤ Q) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2)
    (hu : b - a ≤ 1) (hlarge : 24 * (1 + Real.log Q) ≤ (b - a) * Q) :
    (b - a) * (Q : ℝ) ^ 2 / 16 ≤ ((fareySlopes Q a b).card : ℝ) := by
  classical
  have hu0 : 0 ≤ b - a := sub_nonneg.mpr hab
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hmain : ((slopePairs Q a b).card : ℝ) ≤
      ((coprimeSlopePairs Q a b).card : ℝ) +
      ∑ m ∈ Finset.Icc 2 Q, ((divisibleSlopePairs Q a b m).card : ℝ) := by
    exact_mod_cast slopePairs_card_le_coprime_add_divisible Q a b
  have hsum : ∑ m ∈ Finset.Icc 2 Q, ((divisibleSlopePairs Q a b m).card : ℝ) ≤
      (b - a) / 2 * (Q : ℝ) ^ 2 * (3 / 4) + 3 / 2 * Q * Real.log Q := by
    calc
      _ ≤ ∑ m ∈ Finset.Icc 2 Q,
          ((b - a) / 2 * (Q : ℝ) ^ 2 * (1 / (m : ℝ) ^ 2) +
            3 / 2 * Q * (1 / (m : ℝ))) := by
        apply Finset.sum_le_sum
        intro m hm
        have hmpos : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
        have hcb := divisibleSlopePairs_card_bound ha hab hu Q m hmpos
        convert hcb using 1 <;> ring
      _ = (b - a) / 2 * (Q : ℝ) ^ 2 * (∑ m ∈ Finset.Icc 2 Q, 1 / (m : ℝ) ^ 2) +
          3 / 2 * Q * (∑ m ∈ Finset.Icc 2 Q, 1 / (m : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (sum_inverse_square_le Q) (by positivity))
          (mul_le_mul_of_nonneg_left (sum_inverse_le_log hQ) (by positivity))
  have hraw := (slopePairs_card_bounds ha hab Q).1
  have hgood : (b - a) * (Q : ℝ) ^ 2 / 16 ≤ ((coprimeSlopePairs Q a b).card : ℝ) := by
    have hlog0 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
    have hlargemul := mul_le_mul_of_nonneg_right hlarge hQr.le
    nlinarith
  have himage : ((coprimeSlopePairs Q a b).image
      (fun pq => (pq.2 : ℚ) / pq.1)).card = (coprimeSlopePairs Q a b).card :=
    Finset.card_image_iff.mpr (slopePair_ratio_injOn Q a b)
  have hsub := Finset.card_le_card (coprimeSlopePairs_image_subset ha hab hb Q)
  rw [himage] at hsub
  exact hgood.trans (by exact_mod_cast hsub)

end DotProductSet
