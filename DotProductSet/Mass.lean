import DotProductSet.Clouds
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Hausdorff dimension `(m + 3)/2` and zero endpoint Hausdorff measure

The limit set of the recursive construction carries the push-forward of the fair
coin measure. For `r_(j+1) ≤ r < r_j`, a ball of radius `r` meets a single parent,
and its mass is at most (number of children of that parent within `2r`) × `Z_(j+1)⁻¹`.
The normalised cloud count and `Z_(j+1) = Z_j M_j` give
`μ(B(z, r)) ≤ K r^t (1/(Z_(j+1) r_(j+1)^t) + 1/(Z_j r_j^t))`, bounded by the
Frostman constant of the scales for every `t < (m+3)/2`. The level covers give
zero `(m+3)/2`-dimensional Hausdorff measure.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Metric EMetric Set Filter
open scoped Topology ENNReal NNReal

noncomputable section

namespace DotProductSet

section General
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The mass distribution principle in the standard Hausdorff measure. -/
theorem measure_le_mul_hausdorff_of_closedBall
    (μ : Measure X) (s : ℝ) (C : ℝ≥0∞) (hC : C ≠ 0) (hCtop : C ≠ ∞)
    (hball : ∀ z : X, ∀ r : ℝ, 0 ≤ r →
      μ (closedBall z r) ≤ C * (ENNReal.ofReal r) ^ s) (E : Set X) :
    μ E ≤ C * Measure.hausdorffMeasure s E := by
  have hle : C⁻¹ • μ ≤ Measure.hausdorffMeasure s := by
    apply Measure.le_hausdorffMeasure s (C⁻¹ • μ) 1 (by norm_num)
    intro t ht
    by_cases hne : t.Nonempty
    · obtain ⟨z, hz⟩ := hne
      have hfin : ediam t ≠ ∞ := ne_top_of_le_ne_top (by norm_num) ht
      have hsub : t ⊆ closedBall z (diam t) := by
        intro y hy
        exact dist_le_diam_of_mem' hfin hy hz
      have hb := (measure_mono hsub).trans (hball z (diam t) diam_nonneg)
      have heq : ENNReal.ofReal (diam t) = ediam t := by
        exact ENNReal.ofReal_toReal hfin
      rw [heq] at hb
      simp only [Measure.smul_apply, smul_eq_mul]
      calc
        C⁻¹ * μ t ≤ C⁻¹ * (C * ediam t ^ s) := mul_le_mul_of_nonneg_left hb zero_le
        _ = ediam t ^ s := by rw [← mul_assoc, ENNReal.inv_mul_cancel hC hCtop, one_mul]
    · simp only [not_nonempty_iff_eq_empty] at hne
      simp [hne]
  have h := hle E
  simp only [Measure.smul_apply, smul_eq_mul] at h
  calc
    μ E = C * (C⁻¹ * μ E) := by rw [← mul_assoc, ENNReal.mul_inv_cancel hC hCtop, one_mul]
    _ ≤ C * Measure.hausdorffMeasure s E := mul_le_mul_of_nonneg_left h zero_le

/-- Positive-radius estimates force the radius-zero mass to vanish as well. -/
theorem closedBall_bound_zero_extension
    (μ : Measure X) (s : ℝ) (hs : 0 < s) (C : ℝ≥0∞) (hCtop : C ≠ ∞)
    {rad : ℕ → ℝ} (hrad : ∀ j, 0 < rad j) (hrad0 : Tendsto rad atTop (𝓝 0))
    (hball : ∀ z : X, ∀ r : ℝ, 0 < r →
      μ (closedBall z r) ≤ C * (ENNReal.ofReal r) ^ s) :
    ∀ z : X, ∀ r : ℝ, 0 ≤ r →
      μ (closedBall z r) ≤ C * (ENNReal.ofReal r) ^ s := by
  intro z r hr
  rcases hr.eq_or_lt with hzero | hpos
  · subst r
    have hradius : Tendsto (fun j => ENNReal.ofReal (rad j)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrad0
    have hcost : Tendsto (fun j => C * (ENNReal.ofReal (rad j)) ^ s) atTop (𝓝 0) :=
      (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hCtop hs).comp hradius
    have hzero : μ (closedBall z 0) ≤ 0 := ge_of_tendsto hcost (Eventually.of_forall fun j =>
      (measure_mono (closedBall_subset_closedBall (hrad j).le)).trans
        (hball z (rad j) (hrad j)))
    simpa [ENNReal.zero_rpow_of_pos hs] using hzero
  · exact hball z r hpos

/-- A positive measure satisfying a Frostman bound gives the standard lower bound. -/
theorem le_dimH_of_closedBall_bound
    (μ : Measure X) (s : ℝ≥0) (C : ℝ≥0∞) (hC : C ≠ 0) (hCtop : C ≠ ∞)
    (hball : ∀ z : X, ∀ r : ℝ, 0 ≤ r →
      μ (closedBall z r) ≤ C * (ENNReal.ofReal r) ^ (s : ℝ))
    (E : Set X) (hpos : μ E ≠ 0) :
    (s : ℝ≥0∞) ≤ dimH E := by
  apply le_dimH_of_hausdorffMeasure_ne_zero
  intro hzero
  have h := measure_le_mul_hausdorff_of_closedBall μ s C hC hCtop hball E
  rw [hzero, mul_zero] at h
  exact hpos (bot_unique h)

/-- Finite covers with vanishing diameter and vanishing cost give zero Hausdorff measure. -/
theorem hausdorff_zero_of_finite_covers
    (E : Set X) (s : ℝ) (hs : 0 ≤ s) {ι : ℕ → Type*} [∀ j, Fintype (ι j)]
    (cover : ∀ j, ι j → Set X) (r cost : ℕ → ℝ≥0∞)
    (hr : Tendsto r atTop (𝓝 0)) (hcost : Tendsto cost atTop (𝓝 0))
    (hcover : ∀ j, E ⊆ ⋃ i, cover j i)
    (hdiam : ∀ j i, ediam (cover j i) ≤ r j)
    (hsum : ∀ j, ∑ i : ι j, r j ^ s ≤ cost j) :
    Measure.hausdorffMeasure s E = 0 := by
  apply bot_unique
  calc
    Measure.hausdorffMeasure s E ≤
        liminf (fun j => ∑ i, ediam (cover j i) ^ s) atTop :=
      Measure.hausdorffMeasure_le_liminf_sum s E r hr cover
        (Eventually.of_forall hdiam) (Eventually.of_forall hcover)
    _ ≤ liminf cost atTop := by
      apply Filter.liminf_le_liminf
      · exact Eventually.of_forall fun j =>
          (Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (hdiam j i) hs).trans (hsum j)
      · isBoundedDefault
      · isBoundedDefault
    _ = 0 := hcost.liminf_eq

theorem ediam_closedBall_le (z : X) {r : ℝ} (hr : 0 ≤ r) :
    ediam (closedBall z r) ≤ ENNReal.ofReal (2 * r) := by
  apply ediam_le_of_forall_dist_le
  intro x hx y hy
  exact (dist_triangle x z y).trans (by
    rw [dist_comm z y]
    simpa [two_mul] using add_le_add hx hy)

theorem intersecting_parent_unique {α : Type*} (c : α → X) (R r : ℝ) (z : X)
    (hr : r < R) (hsep : ∀ a b, a ≠ b → 4 * R ≤ dist (c a) (c b))
    {a b : α}
    (ha : (closedBall z r ∩ closedBall (c a) R).Nonempty)
    (hb : (closedBall z r ∩ closedBall (c b) R).Nonempty) : a = b := by
  by_contra hab
  obtain ⟨x, hxz, hxa⟩ := ha
  obtain ⟨y, hyz, hyb⟩ := hb
  have hs := hsep a b hab
  have h₁ := dist_triangle (c a) x (c b)
  have h₂ := dist_triangle x z (c b)
  have h₃ := dist_triangle z y (c b)
  have hxa' : dist x (c a) ≤ R := hxa
  have hyb' : dist y (c b) ≤ R := hyb
  have hxz' : dist x z ≤ r := hxz
  have hyz' : dist y z ≤ r := hyz
  rw [dist_comm (c a) x] at h₁
  rw [dist_comm z y] at h₃
  linarith

/-- The mass in a test ball is at most its local child count times one child mass. -/
theorem ball_mass_le_local_center_count
    {α β : Type*} [Fintype α] [Fintype β]
    (μ : Measure X) (E : Set X) (hSupport : μ Eᶜ = 0)
    (parent : β → α) (parentCenter : α → X) (childCenter : β → X)
    (R rn r : ℝ) (z : X) (hrn : rn ≤ r) (hr : r < R)
    (hCover : E ⊆ ⋃ b, closedBall (childCenter b) rn)
    (hNest : ∀ b, closedBall (childCenter b) rn ⊆ closedBall (parentCenter (parent b)) R)
    (hSep : ∀ a b, a ≠ b → 4 * R ≤ dist (parentCenter a) (parentCenter b))
    (w A : ℝ≥0∞)
    (hMass : ∀ b, μ (closedBall (childCenter b) rn) ≤ w)
    (hCount : ∀ a (S : Finset β), (∀ b ∈ S, parent b = a ∧ dist (childCenter b) z ≤ 2 * r) →
      (S.card : ℝ≥0∞) ≤ A) :
    μ (closedBall z r) ≤ A * w := by
  classical
  let active : Finset β := Finset.univ.filter fun b =>
    (closedBall z r ∩ closedBall (childCenter b) rn).Nonempty
  have hActive : closedBall z r ∩ E ⊆ ⋃ b ∈ active, closedBall (childCenter b) rn := by
    intro x hx
    obtain ⟨b, hb⟩ := mem_iUnion.mp (hCover hx.2)
    refine mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨?_, hb⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hx.1, hb⟩⟩
  have hmass : μ (closedBall z r) ≤ (active.card : ℝ≥0∞) * w := by
    calc
      μ (closedBall z r) ≤ μ ((closedBall z r ∩ E) ∪ Eᶜ) := measure_mono (by
        intro x hx
        by_cases he : x ∈ E
        · exact Or.inl ⟨hx, he⟩
        · exact Or.inr he)
      _ ≤ μ (closedBall z r ∩ E) + μ Eᶜ := measure_union_le _ _
      _ = μ (closedBall z r ∩ E) := by rw [hSupport, add_zero]
      _ ≤ μ (⋃ b ∈ active, closedBall (childCenter b) rn) := measure_mono hActive
      _ ≤ ∑ b ∈ active, μ (closedBall (childCenter b) rn) := measure_biUnion_finset_le _ _
      _ ≤ ∑ b ∈ active, w := Finset.sum_le_sum fun b hb => hMass b
      _ = (active.card : ℝ≥0∞) * w := by simp
  by_cases hne : active.Nonempty
  · obtain ⟨b₀, hb₀⟩ := hne
    have h₀ : (closedBall z r ∩ closedBall (parentCenter (parent b₀)) R).Nonempty := by
      obtain ⟨x, hx, hb⟩ := (Finset.mem_filter.mp hb₀).2
      exact ⟨x, hx, hNest b₀ hb⟩
    have hc : (active.card : ℝ≥0∞) ≤ A := by
      apply hCount (parent b₀) active
      intro b hb
      obtain ⟨x, hx, hxb⟩ := (Finset.mem_filter.mp hb).2
      have hp : parent b = parent b₀ := intersecting_parent_unique parentCenter R r z hr hSep
        ⟨x, hx, hNest b hxb⟩ h₀
      have hx' : dist x z ≤ r := hx
      have hb' : dist x (childCenter b) ≤ rn := hxb
      have hd := dist_triangle (childCenter b) x z
      rw [dist_comm (childCenter b) x] at hd
      exact ⟨hp, by linarith⟩
    exact hmass.trans (mul_le_mul_of_nonneg_right hc zero_le)
  · have he : active = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hz : μ (closedBall z r) ≤ 0 := by simpa [he] using hmass
    exact hz.trans zero_le

end General

/-- Lower bounds for every smaller exponent give the lower bound at the endpoint. -/
theorem le_dimH_of_lower_bounds {X : Type*} [EMetricSpace X] (E : Set X) (s : ℝ≥0)
    (hLower : ∀ t : ℝ≥0, t < s → (t : ℝ≥0∞) ≤ dimH E) : (s : ℝ≥0∞) ≤ dimH E := by
  by_contra hn
  have hlt : dimH E < (s : ℝ≥0∞) := lt_of_not_ge hn
  obtain ⟨t, hlo, hhi⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hts : t < s := ENNReal.coe_lt_coe.mp hhi
  exact absurd hlo (not_lt.mpr (hLower t hts))

variable {m : ℕ}

/-! ### The constructed set -/

/-- The nested-ball tree of the construction. -/
def tree (m : ℕ) : BallTree (Sp m) := (recipe m).toTree

/-- The constructed compact set. -/
def source (m : ℕ) : Set (Sp m) := (tree m).limitSet

/-- The critical exponent as a nonnegative real, in the form `((m + 2) + 1)/2`. -/
def sNN (m : ℕ) : ℝ≥0 := (((m + 2 : ℕ) : ℝ≥0) + 1) / 2

theorem sNN_coe (m : ℕ) : ((sNN m : ℝ≥0) : ℝ) = Scales.s m := by
  unfold sNN Scales.s
  push_cast
  ring

theorem exists_radius_bracket {r : ℝ} (hr : 0 < r) (hsmall : r < Scales.radius m 0) :
    ∃ j, Scales.radius m (j + 1) ≤ r ∧ r < Scales.radius m j := by
  classical
  have hev := (Scales.radius_tendsto_zero m).eventually (gt_mem_nhds hr)
  obtain ⟨k, hk⟩ := eventually_atTop.mp hev
  have hex : ∃ k, Scales.radius m k ≤ r := ⟨k, (hk k le_rfl).le⟩
  have hne : Nat.find hex ≠ 0 := by
    intro h
    have ht := Nat.find_spec hex
    rw [h] at ht
    exact hsmall.not_ge ht
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
  refine ⟨j, ?_, ?_⟩
  · simpa [hj] using Nat.find_spec hex
  · have h := Nat.find_min hex (by omega : j < Nat.find hex)
    exact lt_of_not_ge h

/-- The intermediate-scale mass estimate, from the normalised cloud count. -/
theorem intermediate_mass (t : ℝ) (j : ℕ) (z : Sp m) {r : ℝ}
    (hrn : Scales.radius m (j + 1) ≤ r) (hr : r < Scales.radius m j) :
    (tree m).measure (closedBall z r) ≤
      ENNReal.ofReal ((2 * r / (2 * Scales.radius m (j + 1))) ^ t * Kc m +
        (2 * r / (2 * Scales.radius m j)) ^ t * (Kc m * Scales.M m j)) *
        ((2 : ℝ≥0∞) ^ Scales.length m (j + 1))⁻¹ := by
  apply ball_mass_le_local_center_count (tree m).measure (tree m).limitSet
    (tree m).measure_compl_limitSet ((recipe m).parent j) ((recipe m).center j)
    ((recipe m).center (j + 1)) (Scales.radius m j) (Scales.radius m (j + 1)) r z hrn hr
  · exact (tree m).cover (j + 1)
  · exact (recipe m).ball_parent_subset j
  · exact (recipe m).center_separated j
  · intro u
    exact ((tree m).ball_mass_all (j + 1) u).le
  · intro a S hS
    have hcount := selectedCloud_count ((recipe m).position j a).2 ((recipe m).kind j a) z t
      (ρ := 2 * r) (by linarith) (by linarith)
    have hle : S.card ≤
        ((selectedCloud m j ((recipe m).position j a).1 ((recipe m).position j a).2
          ((recipe m).kind j a)).filter (fun y => dist y z ≤ 2 * r)).card := by
      apply Finset.card_le_card_of_injOn ((recipe m).center (j + 1))
      · intro b hb
        obtain ⟨hpa, hd⟩ := hS b hb
        subst hpa
        refine Finset.mem_filter.mpr ⟨?_, hd⟩
        exact selectedChild_mem m j _ _ _ ((recipe m).block j b)
      · intro b _ b' _ he
        by_contra hne
        have h4 := (recipe m).center_separated (j + 1) b b' hne
        rw [he, dist_self] at h4
        have h5 : 0 < (recipe m).radius (j + 1) := (recipe m).radius_pos (j + 1)
        linarith
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal ((Nat.cast_le.mpr hle).trans hcount)

/-- A uniform Frostman bound for every exponent below `(m + 3)/2`. -/
theorem frostman (t : ℝ) (ht0 : 0 ≤ t) (hts : t < Scales.s m) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ ∀ z : Sp m, ∀ r : ℝ, 0 < r →
      (tree m).measure (closedBall z r) ≤ C * (ENNReal.ofReal r) ^ t := by
  obtain ⟨c, hc, hcZ⟩ := Scales.frostman_constant m hts
  have hKc : 0 < Kc m := by unfold Kc; positivity
  have hKpos : 0 < max (Scales.radius m 0 ^ (-t)) (2 * Kc m / c) :=
    lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨ENNReal.ofReal (max (Scales.radius m 0 ^ (-t)) (2 * Kc m / c)),
    ENNReal.ofReal_ne_zero_iff.mpr hKpos, ENNReal.ofReal_ne_top, ?_⟩
  intro z r hr
  rw [ENNReal.ofReal_rpow_of_nonneg hr.le ht0, ← ENNReal.ofReal_mul hKpos.le]
  have hrt : 0 ≤ r ^ t := (Real.rpow_pos_of_pos hr _).le
  by_cases hsmall : r < Scales.radius m 0
  · obtain ⟨j, hjlow, hjhigh⟩ := exists_radius_bracket hr hsmall
    refine (intermediate_mass t j z hjlow hjhigh).trans ?_
    have hZ1 : (0 : ℝ) < Scales.Z m (j + 1) := by exact_mod_cast Scales.Z_pos m (j + 1)
    have hZ : ((2 : ℝ≥0∞) ^ Scales.length m (j + 1))⁻¹ =
        ENNReal.ofReal ((Scales.Z m (j + 1) : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hZ1, ENNReal.ofReal_natCast]
      congr 1
      simp [Scales.Z]
    have hr' := Scales.radius_pos m (j + 1)
    have hR := Scales.radius_pos m j
    have hB : 0 ≤ (2 * r / (2 * Scales.radius m (j + 1))) ^ t * Kc m +
        (2 * r / (2 * Scales.radius m j)) ^ t * (Kc m * Scales.M m j) := by
      have h1 : 0 ≤ (2 * r / (2 * Scales.radius m (j + 1))) ^ t :=
        Real.rpow_nonneg (by positivity) _
      have h2 : 0 ≤ (2 * r / (2 * Scales.radius m j)) ^ t :=
        Real.rpow_nonneg (by positivity) _
      have h3 : (0 : ℝ) ≤ Scales.M m j := Nat.cast_nonneg _
      positivity
    rw [hZ, ← ENNReal.ofReal_mul hB]
    apply ENNReal.ofReal_le_ofReal
    have hZj : (0 : ℝ) < Scales.Z m j := by exact_mod_cast Scales.Z_pos m j
    have hM : (0 : ℝ) < Scales.M m j := by exact_mod_cast Scales.M_pos m j
    have hZs : (Scales.Z m (j + 1) : ℝ) = Scales.Z m j * Scales.M m j := by
      exact_mod_cast Scales.Z_succ m j
    have c1 := hcZ (j + 1)
    have c2 := hcZ j
    rw [hZs] at c1
    have e1 : (2 * r / (2 * Scales.radius m (j + 1))) ^ t =
        r ^ t / Scales.radius m (j + 1) ^ t := by
      rw [mul_div_mul_left _ _ two_ne_zero, Real.div_rpow hr.le hr'.le]
    have e2 : (2 * r / (2 * Scales.radius m j)) ^ t = r ^ t / Scales.radius m j ^ t := by
      rw [mul_div_mul_left _ _ two_ne_zero, Real.div_rpow hr.le hR.le]
    rw [e1, e2, hZs]
    have hKr : 0 ≤ Kc m * r ^ t := mul_nonneg hKc.le hrt
    have hT1 : r ^ t / Scales.radius m (j + 1) ^ t * Kc m *
        ((Scales.Z m j : ℝ) * Scales.M m j)⁻¹ ≤ Kc m * r ^ t / c := by
      rw [show r ^ t / Scales.radius m (j + 1) ^ t * Kc m *
          ((Scales.Z m j : ℝ) * Scales.M m j)⁻¹ =
          Kc m * r ^ t / ((Scales.Z m j : ℝ) * Scales.M m j * Scales.radius m (j + 1) ^ t) by
        ring]
      exact div_le_div_of_nonneg_left hKr hc c1
    have hT2 : r ^ t / Scales.radius m j ^ t * (Kc m * Scales.M m j) *
        ((Scales.Z m j : ℝ) * Scales.M m j)⁻¹ ≤ Kc m * r ^ t / c := by
      rw [show r ^ t / Scales.radius m j ^ t * (Kc m * Scales.M m j) *
          ((Scales.Z m j : ℝ) * Scales.M m j)⁻¹ =
          Kc m * r ^ t / ((Scales.Z m j : ℝ) * Scales.radius m j ^ t) *
            ((Scales.M m j : ℝ) * (Scales.M m j : ℝ)⁻¹) by ring,
        mul_inv_cancel₀ hM.ne', mul_one]
      exact div_le_div_of_nonneg_left hKr hc c2
    have hsum : Kc m * r ^ t / c + Kc m * r ^ t / c ≤
        max (Scales.radius m 0 ^ (-t)) (2 * Kc m / c) * r ^ t := by
      have e : Kc m * r ^ t / c + Kc m * r ^ t / c = (2 * Kc m / c) * r ^ t := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hrt
    calc (r ^ t / Scales.radius m (j + 1) ^ t * Kc m +
          r ^ t / Scales.radius m j ^ t * (Kc m * Scales.M m j)) *
          ((Scales.Z m j : ℝ) * Scales.M m j)⁻¹
        = r ^ t / Scales.radius m (j + 1) ^ t * Kc m *
            ((Scales.Z m j : ℝ) * Scales.M m j)⁻¹ +
          r ^ t / Scales.radius m j ^ t * (Kc m * Scales.M m j) *
            ((Scales.Z m j : ℝ) * Scales.M m j)⁻¹ := add_mul _ _ _
      _ ≤ Kc m * r ^ t / c + Kc m * r ^ t / c := add_le_add hT1 hT2
      _ ≤ _ := hsum
  · have hbig : Scales.radius m 0 ≤ r := le_of_not_gt hsmall
    have h0 := Scales.radius_pos m 0
    have hm := Real.rpow_le_rpow h0.le hbig ht0
    have hunit : Scales.radius m 0 ^ (-t) * Scales.radius m 0 ^ t = 1 := by
      rw [← Real.rpow_add h0]
      simp
    have hcost : 1 ≤ max (Scales.radius m 0 ^ (-t)) (2 * Kc m / c) * r ^ t := by
      calc (1 : ℝ) = Scales.radius m 0 ^ (-t) * Scales.radius m 0 ^ t := hunit.symm
        _ ≤ Scales.radius m 0 ^ (-t) * r ^ t :=
          mul_le_mul_of_nonneg_left hm (Real.rpow_pos_of_pos h0 _).le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hrt
    calc (tree m).measure (closedBall z r) ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal hcost

/-- Zero Hausdorff measure at the critical exponent, from the level covers. -/
theorem source_hausdorff_zero :
    Measure.hausdorffMeasure (Scales.s m) (source m) = 0 := by
  have hs0 : 0 ≤ Scales.s m := by unfold Scales.s; positivity
  let r : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (2 * Scales.radius m j)
  let cost : ℕ → ℝ≥0∞ := fun j =>
    ENNReal.ofReal ((Scales.Z m j : ℝ) * (2 * Scales.radius m j) ^ Scales.s m)
  apply hausdorff_zero_of_finite_covers (source m) (Scales.s m) hs0
    (fun j u => (tree m).ball j u) r cost
  · have hReal : Tendsto (fun j => (2 : ℝ) * Scales.radius m j) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).mul
          (Scales.radius_tendsto_zero m)
    change Tendsto (fun j => ENNReal.ofReal (2 * Scales.radius m j)) atTop (𝓝 0)
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hReal
  · change Tendsto (fun j => ENNReal.ofReal
        ((Scales.Z m j : ℝ) * (2 * Scales.radius m j) ^ Scales.s m)) atTop (𝓝 0)
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Scales.endpoint_cost_tendsto m)
  · exact (tree m).cover
  · intro j u
    exact ediam_closedBall_le _ (Scales.radius_pos m j).le
  · intro j
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, (tree m).word_card]
    change (Scales.Z m j : ℝ≥0∞) * (ENNReal.ofReal (2 * Scales.radius m j)) ^ Scales.s m ≤ _
    have hZcast : (Scales.Z m j : ℝ≥0∞) = ENNReal.ofReal (Scales.Z m j : ℝ) := by simp
    rw [ENNReal.ofReal_rpow_of_nonneg (by have := Scales.radius_pos m j; positivity) hs0,
      hZcast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- The exact Hausdorff dimension of the constructed set. -/
theorem source_dimH : dimH (source m) = (sNN m : ℝ≥0∞) := by
  apply le_antisymm
  · have h : Measure.hausdorffMeasure ((sNN m : ℝ)) (source m) ≠ ∞ := by
      rw [sNN_coe, source_hausdorff_zero]
      exact ENNReal.zero_ne_top
    exact dimH_le_of_hausdorffMeasure_ne_top h
  · apply le_dimH_of_lower_bounds
    intro t hts
    by_cases ht0 : t = 0
    · rw [ht0]
      simp
    have htpos : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
    have hts' : (t : ℝ) < Scales.s m := by
      rw [← sNN_coe]
      exact NNReal.coe_lt_coe.mpr hts
    obtain ⟨C, hC, hCtop, hball⟩ := frostman (m := m) t htpos.le hts'
    have hall := closedBall_bound_zero_extension (tree m).measure t htpos C hCtop
      (Scales.radius_pos m) (Scales.radius_tendsto_zero m) hball
    apply le_dimH_of_closedBall_bound (tree m).measure t C hC hCtop hall
    rw [source, (tree m).measure_limitSet]
    exact one_ne_zero

end DotProductSet
