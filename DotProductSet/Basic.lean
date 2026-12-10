import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Euclidean space of dimension `m + 2`

The construction is carried out in `EuclideanSpace ℝ (Fin (m + 2))`, so that the
coordinates `0` (radial) and `1` (first slope) exist literally. The main theorem
(`DotProductSet.exists_counterexample`) is stated for every dimension `n ≥ 2`.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace DotProductSet

/-- Euclidean space of dimension `m + 2`. -/
abbrev Sp (m : ℕ) := EuclideanSpace ℝ (Fin (m + 2))

/-- A point given by its coordinate function. -/
def vec {m : ℕ} (f : Fin (m + 2) → ℝ) : Sp m := WithLp.toLp 2 f

@[simp] theorem vec_apply {m : ℕ} (f : Fin (m + 2) → ℝ) (i : Fin (m + 2)) :
    vec f i = f i := rfl

theorem vec_coords {m : ℕ} (x : Sp m) : vec (fun i => x i) = x := rfl

/-- The pinned inner-product image, in any real inner product space. -/
def pinnedImage {E : Type*} [Inner ℝ E] (x : E) (S : Set E) : Set ℝ :=
  (fun y => inner ℝ x y) '' S

theorem inner_vec {m : ℕ} (f g : Fin (m + 2) → ℝ) :
    inner ℝ (vec f) (vec g) = ∑ i, f i * g i := by
  simp [vec, PiLp.inner_apply, mul_comm]

/-- Each coordinate displacement is bounded by the Euclidean distance. -/
theorem coord_le_dist {m : ℕ} (x y : Sp m) (i : Fin (m + 2)) :
    |x i - y i| ≤ dist x y := by
  simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i

/-- The Euclidean distance is at most the sum of the coordinate displacements. -/
theorem dist_le_sum_coords {m : ℕ} (x y : Sp m) :
    dist x y ≤ ∑ i, |x i - y i| := by
  have hd : dist x y ^ 2 = ∑ i, |x i - y i| ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp [Real.dist_eq]
  have hs : ∑ i, |x i - y i| ^ 2 ≤ (∑ i, |x i - y i|) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => abs_nonneg _)
  have h0 : 0 ≤ ∑ i, |x i - y i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  nlinarith [dist_nonneg (x := x) (y := y)]

/-- A uniform coordinate bound gives a Euclidean bound. -/
theorem dist_le_of_coords {m : ℕ} {x y : Sp m} {A : ℝ}
    (h : ∀ i, |x i - y i| ≤ A) : dist x y ≤ (m + 2) * A := by
  calc
    dist x y ≤ ∑ i, |x i - y i| := dist_le_sum_coords x y
    _ ≤ ∑ _i : Fin (m + 2), A := Finset.sum_le_sum fun i _ => h i
    _ = (m + 2) * A := by simp

/-- The base point with every coordinate equal to one. -/
def ones (m : ℕ) : Sp m := vec fun _ => 1

theorem norm_ones_le (m : ℕ) : ‖ones m‖ ≤ (m + 2 : ℝ) := by
  have h := dist_le_of_coords (x := ones m) (y := 0) (A := 1) (by
    intro i
    simp [ones])
  simpa [dist_zero_right] using h

end DotProductSet
