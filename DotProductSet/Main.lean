import DotProductSet.Mass
import DotProductSet.Pinned

/-!
# The main theorem in every dimension `n ≥ 2`

The statement uses only mathlib's `EuclideanSpace ℝ (Fin n)`, `dimH`,
`Measure.hausdorffMeasure`, the real inner product and Lebesgue `volume` on `ℝ`.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace DotProductSet

/-- For every `n ≥ 2` there is a nonempty compact set `E ⊆ ℝⁿ` with Hausdorff dimension
`(n + 1)/2` and zero `(n + 1)/2`-dimensional Hausdorff measure such that, for every
`x ∈ E`, the complete pinned inner-product image `{⟪x, y⟫ : y ∈ E}` has Lebesgue
measure zero. -/
theorem exists_counterexample (n : ℕ) (hn : 2 ≤ n) :
    ∃ E : Set (EuclideanSpace ℝ (Fin n)), E.Nonempty ∧ IsCompact E ∧
      dimH E = ((((n : ℝ≥0) + 1) / 2 : ℝ≥0) : ℝ≥0∞) ∧
      Measure.hausdorffMeasure (((n : ℝ) + 1) / 2) E = 0 ∧
      ∀ x ∈ E, volume ((fun y => inner ℝ x y) '' E) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨source m, (tree m).limitSet_nonempty, (tree m).limitSet_compact, source_dimH, ?_,
    all_pinned_null⟩
  have h : (((m + 2 : ℕ) : ℝ) + 1) / 2 = Scales.s m := by
    unfold Scales.s
    push_cast
    ring
  rw [h]
  exact source_hausdorff_zero

end DotProductSet
