import DotProductSet.Mass

/-!
# Every pinned inner-product image is null

For a pin `x` and a level `ℓ`, the designated-ball rule gives arbitrarily late
transitions `j` at which the pin's parent is a ray parent while every parent outside
the pin's level-`ℓ` ball is a grid parent. The pin is then within `r_(j+1)` of a ray
point `t ζ` with `ζ = P / q`, `P k ≤ 2Q`, and every target outside the level-`ℓ` ball
is within `r_(j+1)` of a grid point `g_a + h i`. The integer identity
`⟪t ζ, g_a + h i⟫ = ⟪t ζ, g_a⟫ + (t h / q) Σ P_k i_k` with `Σ P_k i_k < 2 (m+2) Q N`
covers that part of the pinned image by `Z_j · 2 (m+2) Q N` intervals of length
`4 (m+3) r_(j+1)`; the total length is at most a constant times `2^(c0 - μ_j) → 0`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

noncomputable section

namespace DotProductSet

variable {m : ℕ}

/-- Both endpoints may move: the bound absorbs the whole future of the tree. -/
theorem inner_approximation {x z y w : Sp m} {r B : ℝ}
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hx : dist x z ≤ r) (hy : dist y w ≤ r)
    (hyB : ‖y‖ ≤ B) (hzB : ‖z‖ ≤ B) :
    |inner ℝ x y - inner ℝ z w| ≤ 2 * B * r := by
  have hid : inner ℝ x y - inner ℝ z w =
      inner ℝ (x - z) y + inner ℝ z (y - w) := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  rw [hid]
  calc
    |inner ℝ (x - z) y + inner ℝ z (y - w)| ≤
        |inner ℝ (x - z) y| + |inner ℝ z (y - w)| := abs_add_le _ _
    _ ≤ ‖x - z‖ * ‖y‖ + ‖z‖ * ‖y - w‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ r * B + B * r := by
      gcongr
      · simpa only [dist_eq_norm] using hx
      · simpa only [dist_eq_norm] using hy
    _ = 2 * B * r := by ring

/-- Points whose address differs from the pin's address among the first `n` digits. -/
def prefixSlice (code : Sp m → ℕ → Bool) (E : Set (Sp m)) (x : Sp m) (n : ℕ) : Set (Sp m) :=
  {y | y ∈ E ∧ ∃ i < n, code y i ≠ code x i}

theorem pinnedImage_subset_prefix_slices {E : Set (Sp m)} {code : Sp m → ℕ → Bool}
    (hcode : InjOn code E) {len : ℕ → ℕ} (hlen : ∀ k, ∃ ℓ, k < len ℓ)
    {x : Sp m} (hx : x ∈ E) :
    pinnedImage x E ⊆
      {inner ℝ x x} ∪ ⋃ ℓ, pinnedImage x (prefixSlice code E x (len ℓ)) := by
  rintro u ⟨y, hy, rfl⟩
  by_cases hyx : y = x
  · left; simp [hyx]
  · right
    have hdiff : ∃ k, code y k ≠ code x k := by
      by_contra h
      push Not at h
      exact hyx (hcode hy hx (funext h))
    obtain ⟨k, hk⟩ := hdiff
    obtain ⟨ℓ, hℓ⟩ := hlen k
    exact mem_iUnion.2 ⟨ℓ, y, ⟨hy, k, hℓ, hk⟩, rfl⟩

theorem pinned_null_of_prefix_slices {E : Set (Sp m)} {code : Sp m → ℕ → Bool}
    (hcode : InjOn code E) {len : ℕ → ℕ} (hlen : ∀ k, ∃ ℓ, k < len ℓ)
    (hslices : ∀ x ∈ E, ∀ ℓ, volume (pinnedImage x (prefixSlice code E x (len ℓ))) = 0) :
    ∀ x ∈ E, volume (pinnedImage x E) = 0 := by
  intro x hx
  apply measure_mono_null (pinnedImage_subset_prefix_slices hcode hlen hx)
  exact measure_union_null (measure_singleton _) (measure_iUnion_null (hslices x hx))

theorem volume_zero_of_frequent_bounds {F : Set ℝ} {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0))
    (hb : ∃ᶠ j in atTop, volume F ≤ ENNReal.ofReal (a j)) : volume F = 0 := by
  apply nonpos_iff_eq_zero.1
  have hlim : Tendsto (fun j => ENNReal.ofReal (a j)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ha
  exact ge_of_tendsto_of_frequently hlim hb

/-- The exact integer collision identity between a rational ray point and a grid. -/
theorem ray_grid_inner (t h : ℝ) (q : ℕ) (P : Fin (m + 2) → ℕ) (ζ : Fin (m + 2) → ℚ)
    (hζ : ∀ k, (ζ k : ℝ) = (P k : ℝ) / q) (g : Sp m) (i : Fin (m + 2) → ℕ) :
    inner ℝ (rayPoint t ζ) (g + h • vec (fun k => (i k : ℝ))) =
      inner ℝ (rayPoint t ζ) g + (t * h / q) * ((∑ k, P k * i k : ℕ) : ℝ) := by
  have hv : inner ℝ (rayPoint t ζ) (vec fun k => (i k : ℝ)) =
      t / q * ((∑ k, P k * i k : ℕ) : ℝ) := by
    unfold rayPoint
    rw [inner_vec]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hζ k]
    ring
  rw [inner_add_right, real_inner_smul_right, hv]
  ring

/-- The collision index takes fewer than `(m + 2) · 2QN` values. -/
theorem index_lt {N Q : ℕ} (hQ : 1 ≤ Q) (P i : Fin (m + 2) → ℕ)
    (hP : ∀ k, P k ≤ 2 * Q) (hi : ∀ k, i k < N) :
    ∑ k, P k * i k < (m + 2) * (2 * Q * N) := by
  have hlt : ∀ k ∈ Finset.univ, P k * i k < 2 * Q * N := by
    intro k _
    have h1 := Nat.mul_le_mul_right (i k) (hP k)
    have h2 := Nat.mul_le_mul_left (2 * Q) (Nat.succ_le_of_lt (hi k))
    nlinarith
  calc ∑ k, P k * i k < ∑ _k : Fin (m + 2), 2 * Q * N :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt
    _ = (m + 2) * (2 * Q * N) := by simp

/-- A ray pin and a finite family of grids give an explicit interval cover. -/
theorem volume_pinned_le {ι : Type*} [Fintype ι] {N Q q : ℕ} (hQ : 1 ≤ Q)
    (g : ι → Sp m) (t h r B : ℝ) (P : Fin (m + 2) → ℕ) (ζ : Fin (m + 2) → ℚ)
    (hP : ∀ k, P k ≤ 2 * Q) (hζ : ∀ k, (ζ k : ℝ) = (P k : ℝ) / q)
    {x : Sp m} {F : Set (Sp m)} (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hx : dist x (rayPoint t ζ) ≤ r) (hz : ‖rayPoint t ζ‖ ≤ B) (hy : ∀ y ∈ F, ‖y‖ ≤ B)
    (hgrid : ∀ y ∈ F, ∃ a : ι, ∃ i : Fin (m + 2) → Fin N,
      dist y (g a + h • vec (fun k => ((i k : ℕ) : ℝ))) ≤ r) :
    volume (pinnedImage x F) ≤
      ((Fintype.card ι * ((m + 2) * (2 * Q * N)) : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (4 * B * r) := by
  let c : ι × Fin ((m + 2) * (2 * Q * N)) → ℝ := fun a =>
    inner ℝ (rayPoint t ζ) (g a.1) + (t * h / q) * (a.2.val : ℝ)
  have hcover : pinnedImage x F ⊆ ⋃ a, Icc (c a - 2 * B * r) (c a + 2 * B * r) := by
    rintro u ⟨y, hyF, rfl⟩
    obtain ⟨a, i, hg⟩ := hgrid y hyF
    let n : Fin ((m + 2) * (2 * Q * N)) :=
      ⟨∑ k, P k * (i k : ℕ), index_lt hQ P (fun k => (i k : ℕ)) hP (fun k => (i k).isLt)⟩
    have hid : inner ℝ (rayPoint t ζ) (g a + h • vec (fun k => ((i k : ℕ) : ℝ))) = c (a, n) :=
      ray_grid_inner t h q P ζ hζ (g a) (fun k => (i k : ℕ))
    have he := inner_approximation hr hB hx hg (hy y hyF) hz
    rw [hid] at he
    have hab := abs_le.mp he
    exact mem_iUnion.2 ⟨(a, n), by constructor <;> linarith [hab.1, hab.2]⟩
  calc
    volume (pinnedImage x F) ≤ volume (⋃ a, Icc (c a - 2 * B * r) (c a + 2 * B * r)) :=
      measure_mono hcover
    _ ≤ ∑ a, volume (Icc (c a - 2 * B * r) (c a + 2 * B * r)) := measure_iUnion_fintype_le _ _
    _ = ∑ _a : ι × Fin ((m + 2) * (2 * Q * N)), ENNReal.ofReal (4 * B * r) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Real.volume_Icc]
      congr 1
      ring
    _ = ((Fintype.card ι * ((m + 2) * (2 * Q * N)) : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (4 * B * r) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]

/-- Points of the initial ball have norm at most `m + 3`. -/
theorem norm_le_of_initial {y : Sp m} (hy : y ∈ closedBall (ones m) (Scales.radius m 0)) :
    ‖y‖ ≤ (m : ℝ) + 3 := by
  have h1 : dist y (ones m) ≤ Scales.radius m 0 := hy
  have h2 := Scales.radius_zero_small m
  have h3 := norm_ones_le m
  have h4 : ‖y‖ ≤ dist y (ones m) + ‖ones m‖ := by
    have := dist_triangle y (ones m) 0
    simpa [dist_zero_right] using this
  linarith

/-- The child centre of an infinite address, unfolded. -/
theorem center_succ_address (j : ℕ) (b : ℕ → Bool) :
    (recipe m).center (j + 1) (fun i => b i) =
      selectedChild m j ((recipe m).position j (fun i => b i)).1
        ((recipe m).position j (fun i => b i)).2
        (designatedKind (Scales.ell m) j (fun i => b i)) ((recipe m).block j (fun i => b i)) :=
  rfl

/-- At arbitrarily late transitions the pin is near a rational ray point while the whole
slice outside the pin's level-`ℓ` ball is near the grids. -/
theorem slice_configuration {x : Sp m} (hx : x ∈ source m) (ℓ J : ℕ) :
    ∃ j, J ≤ j ∧ ∃ (t : ℝ) (q : ℕ) (P : Fin (m + 2) → ℕ) (ζ : Fin (m + 2) → ℚ),
      (∀ k, P k ≤ 2 * Scales.Q m j) ∧ (∀ k, (ζ k : ℝ) = (P k : ℝ) / q) ∧
      dist x (rayPoint t ζ) ≤ Scales.radius m (j + 1) ∧ ‖rayPoint t ζ‖ ≤ (m : ℝ) + 3 ∧
      ∀ y ∈ prefixSlice (tree m).ambientCode (source m) x (addressLength (Scales.ell m) ℓ),
        ∃ a : (recipe m).Word j, ∃ i : Fin (m + 2) → Fin (Scales.N m j),
          dist y (gridOffset m j ((recipe m).center j a) +
            gridStep m j • vec (fun k => ((i k : ℕ) : ℝ))) ≤ Scales.radius m (j + 1) := by
  obtain ⟨j, hJ, hpin, htargets⟩ :=
    designatedKind_uniform (Scales.ell m) ((tree m).ambientCode x) ℓ J
  have hsel : (recipe m).center (j + 1) (fun i => (tree m).ambientCode x i) ∈
      rayCloud m j ((recipe m).position j (fun i => (tree m).ambientCode x i)).1 := by
    have h := selectedChild_mem m j
      ((recipe m).position j (fun i => (tree m).ambientCode x i)).1
      ((recipe m).position j (fun i => (tree m).ambientCode x i)).2 true
      ((recipe m).block j (fun i => (tree m).ambientCode x i))
    rw [center_succ_address, hpin]
    rcases selectedCloud_sub h with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact absurd h1 (by decide)
    · exact h2
  obtain ⟨t, -, ζ, hζ, hcz⟩ := mem_rayCloud.mp hsel
  have hc := ((recipe m).position j (fun i => (tree m).ambientCode x i)).2
  obtain ⟨q, -, -, P, -, hPQ, hPζ⟩ := dirs_integer (fun i _ => lo_nonneg hc i)
    (fun i _ => hi_le_two hc i) (fun i _ => lo_le_hi m j _ i) hζ
  refine ⟨j, hJ, t, q, P, ζ, hPQ, hPζ, ?_, ?_, ?_⟩
  · rw [hcz]
    exact (tree m).ambientCode_dist_center hx (j + 1)
  · rw [hcz]
    exact norm_le_of_initial ((recipe m).center_mem_initial (j + 1) _)
  · intro y hy
    have hkind := htargets ((tree m).ambientCode y) hy.2
    have hselg : (recipe m).center (j + 1) (fun i => (tree m).ambientCode y i) ∈
        gridCloud m j ((recipe m).position j (fun i => (tree m).ambientCode y i)).1 := by
      have h := selectedChild_mem m j
        ((recipe m).position j (fun i => (tree m).ambientCode y i)).1
        ((recipe m).position j (fun i => (tree m).ambientCode y i)).2 false
        ((recipe m).block j (fun i => (tree m).ambientCode y i))
      rw [center_succ_address, hkind]
      rcases selectedCloud_sub h with ⟨-, h1⟩ | ⟨h2, -⟩
      · exact h1
      · exact absurd h2 (by decide)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hselg
    refine ⟨fun k => (tree m).ambientCode y k, i, ?_⟩
    have he : gridOffset m j ((recipe m).center j (fun k => (tree m).ambientCode y k)) +
        gridStep m j • vec (fun k => ((i k : ℕ) : ℝ)) =
        (recipe m).center (j + 1) (fun k => (tree m).ambientCode y k) := hi
    rw [he]
    exact (tree m).ambientCode_dist_center hy.1 (j + 1)

/-- Every pinned inner-product image of the constructed set is Lebesgue-null. -/
theorem all_pinned_null : ∀ x ∈ source m, volume (pinnedImage x (source m)) = 0 := by
  apply pinned_null_of_prefix_slices (tree m).ambientCode_injOn
    (len := addressLength (Scales.ell m))
    (fun k => ⟨k + 1, lt_of_lt_of_le (Nat.lt_succ_self k)
      (le_addressLength (Scales.ell m) (ell_pos m) (k + 1))⟩)
  intro x hx ℓ
  have hlim : Tendsto (fun j => 8 * ((m : ℝ) + 3) * ((m : ℝ) + 2) *
      Scales.tw ((Scales.c0 m : ℤ) - Scales.mu m j)) atTop (𝓝 0) := by
    simpa using (Scales.cover_budget_tendsto m).const_mul (8 * ((m : ℝ) + 3) * ((m : ℝ) + 2))
  apply volume_zero_of_frequent_bounds hlim
  rw [frequently_atTop]
  intro J
  obtain ⟨j, hJ, t, q, P, ζ, hP, hζ, hxz, hz, hgrid⟩ := slice_configuration hx ℓ J
  refine ⟨j, hJ, ?_⟩
  have hB : (0 : ℝ) ≤ (m : ℝ) + 3 := by positivity
  have hvol := volume_pinned_le (Scales.Q_ge_one m j)
    (fun a : (recipe m).Word j => gridOffset m j ((recipe m).center j a)) t (gridStep m j)
    (Scales.radius m (j + 1)) ((m : ℝ) + 3) P ζ hP hζ (Scales.radius_pos m (j + 1)).le hB hxz hz
    (fun y hy => norm_le_of_initial ((recipe m).limitSet_subset_initial hy.1)) hgrid
  refine hvol.trans ?_
  have hcard : Fintype.card ((recipe m).Word j) = Scales.Z m j := (tree m).word_card j
  rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hbud := Scales.cover_budget m j
  have hfac : 0 ≤ 8 * ((m : ℝ) + 3) * ((m : ℝ) + 2) := by positivity
  push_cast
  calc _ = 8 * ((m : ℝ) + 3) * ((m : ℝ) + 2) *
        ((Scales.Z m j : ℝ) * Scales.Q m j * Scales.N m j * Scales.radius m (j + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbud hfac

end DotProductSet
