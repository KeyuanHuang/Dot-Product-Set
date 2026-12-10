import DotProductSet.Basic
import DotProductSet.Directions
import DotProductSet.Scales
import DotProductSet.Tree
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# The two finite clouds in dimension `m + 2`

For a parent ball of radius `R = r_j` with centre `c` near `(1, …, 1)`, and with
`r' = r_(j+1)`, `σ = R / 2^(m+6)`:
* the grid cloud is the centred cubic grid of `N^(m+2) = M` points with step `σ / N`;
* the ray cloud is `{t ζ}`, where `t` runs over the radial progression of step `4 r'`
  and half-width `σ` around `c 0`, and `ζ` over the rational directions of
  `DotProductSet.dirs` in the window `c / c 0 ± σ`.
Both clouds are contained in `closedBall c (R/4)` and are `4 r'`-separated; the ray
cloud has at least `M` points, and an `M`-point subset is selected. Both clouds
satisfy the local count `#(cloud ∩ B(z, ρ)) ≤ K_m ((ρ/2r')^t + M (ρ/2R)^t)` for
`2r' ≤ ρ ≤ 2R` and every real `t`; the proof expands the product counts as
polynomials with nonnegative coefficients and compares each monomial with its
value at the two endpoints.
-/

set_option linter.unusedSectionVars false

open Set Metric Polynomial

noncomputable section

namespace DotProductSet

/-! ### One-dimensional facts -/

/-- The radial arithmetic progression, including both endpoints. -/
def radialProgression (v r : ℝ) (K : ℕ) : Finset ℝ :=
  (Finset.Icc (-(K : ℤ)) (K : ℤ)).image (fun k : ℤ => v + 4 * r * k)

theorem mem_radialProgression {v r t : ℝ} {K : ℕ} :
    t ∈ radialProgression v r K ↔
      ∃ k : ℤ, -(K : ℤ) ≤ k ∧ k ≤ (K : ℤ) ∧ t = v + 4 * r * k := by
  classical
  simp only [radialProgression, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨k, ⟨hk0, hk1⟩, rfl⟩
    exact ⟨k, hk0, hk1, rfl⟩
  · rintro ⟨k, hk0, hk1, rfl⟩
    exact ⟨k, ⟨hk0, hk1⟩, rfl⟩

theorem radialProgression_card (v : ℝ) {r : ℝ} (hr : r ≠ 0) (K : ℕ) :
    (radialProgression v r K).card = 2 * K + 1 := by
  classical
  rw [radialProgression, Finset.card_image_of_injective _ (show Function.Injective
    (fun k : ℤ => v + 4 * r * k) from by
      intro k l hkl
      have he := mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) hr) (add_left_cancel hkl)
      exact_mod_cast he)]
  apply Int.ofNat_inj.mp
  rw [Int.card_Icc_of_le (-(K : ℤ)) (K : ℤ) (by omega : -(K : ℤ) ≤ (K : ℤ) + 1)]
  push_cast
  ring

theorem radialProgression_displacement {v r t : ℝ} {K : ℕ} (hr : 0 ≤ r)
    (ht : t ∈ radialProgression v r K) : |t - v| ≤ 4 * r * K := by
  obtain ⟨k, hk0, hk1, rfl⟩ := mem_radialProgression.mp ht
  have hk : |(k : ℝ)| ≤ K := by
    apply abs_le.mpr
    constructor <;> exact_mod_cast (by assumption)
  rw [show v + 4 * r * k - v = (4 * r) * k by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 4 * r)]
  exact mul_le_mul_of_nonneg_left hk (by positivity)

theorem radialProgression_spacing {v r t t' : ℝ} {K : ℕ} (hr : 0 < r)
    (ht : t ∈ radialProgression v r K) (ht' : t' ∈ radialProgression v r K)
    (hne : t ≠ t') : 4 * r ≤ |t - t'| := by
  obtain ⟨k, _, _, rfl⟩ := mem_radialProgression.mp ht
  obtain ⟨l, _, _, rfl⟩ := mem_radialProgression.mp ht'
  have hkl : k ≠ l := by intro he; exact hne (by rw [he])
  have hi : (1 : ℤ) ≤ |k - l| := by
    have ha := abs_pos.mpr (sub_ne_zero.mpr hkl)
    omega
  have hir : (1 : ℝ) ≤ |(k : ℝ) - l| := by exact_mod_cast hi
  rw [show v + 4 * r * k - (v + 4 * r * l) = (4 * r) * (k - l) by ring,
    abs_mul, abs_of_pos (by positivity : 0 < 4 * r)]
  nlinarith

/-- An arithmetic progression of step `h` meets an interval of radius `ρ` in at most
`1 + 2ρ/h` points. -/
theorem index_count {N : ℕ} {h : ℝ} (hh : 0 < h) (v w ρ : ℝ) (hρ : 0 ≤ ρ) :
    ((Finset.univ.filter (fun a : Fin N => |v + h * ((a : ℕ) : ℝ) - w| ≤ ρ)).card : ℝ) ≤
      1 + 2 * ρ / h := by
  set I := Finset.univ.filter (fun a : Fin N => |v + h * ((a : ℕ) : ℝ) - w| ≤ ρ) with hI
  have hinj : Set.InjOn (fun a : Fin N => v + h * ((a : ℕ) : ℝ)) I := by
    intro a _ b _ hab
    have h1 := mul_left_cancel₀ hh.ne' ((add_right_inj v).mp hab)
    exact Fin.ext (by exact_mod_cast h1)
  have hc := separated_card_le (I.image (fun a : Fin N => v + h * ((a : ℕ) : ℝ)))
    (a := w - ρ) (b := w + ρ) hh (by linarith)
    (by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      have h1 := abs_le.mp (Finset.mem_filter.mp ha).2
      constructor <;> linarith [h1.1, h1.2])
    (by
      intro x hx y hy hxy
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
      have hab : (a : ℕ) ≠ (b : ℕ) := fun he => hxy (by rw [Fin.ext he])
      have hs := nat_spacing hab
      rw [show v + h * ((a : ℕ) : ℝ) - (v + h * ((b : ℕ) : ℝ)) =
          h * (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) by ring, abs_mul, abs_of_pos hh]
      nlinarith)
  rw [Finset.card_image_of_injOn hinj] at hc
  calc (I.card : ℝ) ≤ 1 + ((w + ρ) - (w - ρ)) / h := hc
    _ = 1 + 2 * ρ / h := by ring

theorem centered_index_bound {N : ℕ} (hN : 0 < N) (i : Fin N) :
    |((i : ℕ) : ℝ) - ((N : ℝ) - 1) / 2| ≤ (N : ℝ) / 2 := by
  have hi0 : 0 ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hiN : ((i : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : i.val + 1 ≤ N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  apply abs_le.mpr
  constructor <;> linarith

/-! ### Polynomials with nonnegative coefficients -/

/-- All coefficients are nonnegative. -/
def NonnegCoeffs (p : ℝ[X]) : Prop := ∀ i, 0 ≤ p.coeff i

theorem nonnegCoeffs_mul {p q : ℝ[X]} (hp : NonnegCoeffs p) (hq : NonnegCoeffs q) :
    NonnegCoeffs (p * q) := by
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

theorem nonnegCoeffs_pow {p : ℝ[X]} (hp : NonnegCoeffs p) (k : ℕ) :
    NonnegCoeffs (p ^ k) := by
  induction k with
  | zero =>
    intro n
    rw [pow_zero, coeff_one]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ]
    exact nonnegCoeffs_mul ih hp

theorem nonnegCoeffs_linear {a : ℝ} (ha : 0 ≤ a) : NonnegCoeffs (1 + C a * X) := by
  intro n
  rw [coeff_add, coeff_one, coeff_C_mul_X]
  split_ifs <;> linarith

/-- A polynomial with nonnegative coefficients, divided by `x^t`, is bounded on
`[A, B]` by the sum of its values at the endpoints: every monomial `x^(i-t)` is
monotone. -/
theorem eval_le_endpoints {p : ℝ[X]} (hp : NonnegCoeffs p) {A B x : ℝ} (t : ℝ)
    (hA : 0 < A) (hAx : A ≤ x) (hxB : x ≤ B) :
    p.eval x ≤ x ^ t * (A ^ (-t) * p.eval A + B ^ (-t) * p.eval B) := by
  have hx : 0 < x := hA.trans_le hAx
  have hB : 0 < B := hx.trans_le hxB
  have key : ∀ i : ℕ, p.coeff i * x ^ i ≤
      x ^ t * (A ^ (-t) * (p.coeff i * A ^ i) + B ^ (-t) * (p.coeff i * B ^ i)) := by
    intro i
    have hc := hp i
    have h1 : x ^ i = x ^ t * x ^ ((i : ℝ) - t) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx]
      congr 1
      ring
    have eA : A ^ (-t) * A ^ i = A ^ ((i : ℝ) - t) := by
      rw [← Real.rpow_natCast A i, ← Real.rpow_add hA]
      congr 1
      ring
    have eB : B ^ (-t) * B ^ i = B ^ ((i : ℝ) - t) := by
      rw [← Real.rpow_natCast B i, ← Real.rpow_add hB]
      congr 1
      ring
    have hpow : x ^ ((i : ℝ) - t) ≤ A ^ (-t) * A ^ i + B ^ (-t) * B ^ i := by
      rw [eA, eB]
      rcases le_total t (i : ℝ) with h | h
      · have h2 := Real.rpow_le_rpow hx.le hxB (by linarith : 0 ≤ (i : ℝ) - t)
        have h3 : 0 ≤ A ^ ((i : ℝ) - t) := (Real.rpow_pos_of_pos hA _).le
        linarith
      · have h2 := Real.rpow_le_rpow_of_nonpos hA hAx (by linarith : (i : ℝ) - t ≤ 0)
        have h3 : 0 ≤ B ^ ((i : ℝ) - t) := (Real.rpow_pos_of_pos hB _).le
        linarith
    have hxt : 0 ≤ x ^ t := (Real.rpow_pos_of_pos hx _).le
    calc p.coeff i * x ^ i = p.coeff i * (x ^ t * x ^ ((i : ℝ) - t)) := by rw [h1]
      _ ≤ p.coeff i * (x ^ t * (A ^ (-t) * A ^ i + B ^ (-t) * B ^ i)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hxt) hc
      _ = _ := by ring
  rw [eval_eq_sum_range, eval_eq_sum_range A, eval_eq_sum_range B, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => key i

/-- The endpoint bound in the normalised form used for the clouds. -/
theorem eval_le_of_endpoints {p : ℝ[X]} (hp : NonnegCoeffs p) {A B x KA KB : ℝ} (t : ℝ)
    (hA : 0 < A) (hAx : A ≤ x) (hxB : x ≤ B)
    (hpA : p.eval A ≤ KA) (hpB : p.eval B ≤ KB) :
    p.eval x ≤ (x / A) ^ t * KA + (x / B) ^ t * KB := by
  have hx : 0 < x := hA.trans_le hAx
  have hB : 0 < B := hx.trans_le hxB
  have h := eval_le_endpoints hp t hA hAx hxB
  have e1 : x ^ t * A ^ (-t) = (x / A) ^ t := by
    rw [Real.div_rpow hx.le hA.le, Real.rpow_neg hA.le, div_eq_mul_inv]
  have e2 : x ^ t * B ^ (-t) = (x / B) ^ t := by
    rw [Real.div_rpow hx.le hB.le, Real.rpow_neg hB.le, div_eq_mul_inv]
  have hA' : 0 ≤ (x / A) ^ t := (Real.rpow_pos_of_pos (div_pos hx hA) _).le
  have hB' : 0 ≤ (x / B) ^ t := (Real.rpow_pos_of_pos (div_pos hx hB) _).le
  calc p.eval x ≤ x ^ t * (A ^ (-t) * p.eval A + B ^ (-t) * p.eval B) := h
    _ = (x ^ t * A ^ (-t)) * p.eval A + (x ^ t * B ^ (-t)) * p.eval B := by ring
    _ = (x / A) ^ t * p.eval A + (x / B) ^ t * p.eval B := by rw [e1, e2]
    _ ≤ (x / A) ^ t * KA + (x / B) ^ t * KB :=
      add_le_add (mul_le_mul_of_nonneg_left hpA hA') (mul_le_mul_of_nonneg_left hpB hB')

/-! ### A coordinate ratio estimate -/

/-- Near `(1, …, 1)`, the slopes `x i / x 0` are `3`-Lipschitz. -/
theorem ratio_lipschitz {m : ℕ} {x y : Sp m} (hx : ∀ i, |x i - 1| ≤ 1 / 100)
    (hy : ∀ i, |y i - 1| ≤ 1 / 100) (i : Fin (m + 2)) :
    |x i / x 0 - y i / y 0| ≤ 3 * dist x y := by
  have hx0 := abs_le.mp (hx 0)
  have hy0 := abs_le.mp (hy 0)
  have hyi := abs_le.mp (hy i)
  have hx0p : 0 < x 0 := by linarith
  have hy0p : 0 < y 0 := by linarith
  have hdi := coord_le_dist x y i
  have hd0 := coord_le_dist x y 0
  have hD : 0 ≤ dist x y := dist_nonneg
  have hxy : 0 < x 0 * y 0 := mul_pos hx0p hy0p
  rw [div_sub_div _ _ hx0p.ne' hy0p.ne', abs_div, abs_of_pos hxy, div_le_iff₀ hxy]
  have hnum : x i * y 0 - x 0 * y i = (x i - y i) * y 0 + y i * (y 0 - x 0) := by ring
  rw [hnum]
  have h1 : |(x i - y i) * y 0| ≤ dist x y * (101 / 100) := by
    rw [abs_mul, abs_of_pos hy0p]
    exact mul_le_mul hdi (by linarith) hy0p.le hD
  have h2 : |y i * (y 0 - x 0)| ≤ (101 / 100) * dist x y := by
    rw [abs_mul]
    have h3 : |y i| ≤ 101 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h4 : |y 0 - x 0| ≤ dist x y := by rw [abs_sub_comm]; exact hd0
    exact mul_le_mul h3 h4 (abs_nonneg _) (by norm_num)
  have hprod : 99 / 100 * (99 / 100) ≤ x 0 * y 0 :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) hx0p.le
  have h5 := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 3 * dist x y)
  calc |(x i - y i) * y 0 + y i * (y 0 - x 0)|
      ≤ |(x i - y i) * y 0| + |y i * (y 0 - x 0)| := abs_add_le _ _
    _ ≤ dist x y * (101 / 100) + (101 / 100) * dist x y := add_le_add h1 h2
    _ ≤ 3 * dist x y * (x 0 * y 0) := by linarith

variable {m : ℕ}

/-! ### Parents near the base point -/

/-- The parent balls produced by the recursion. -/
abbrev SafeParent (m j : ℕ) (c : Sp m) : Prop :=
  closedBall c (Scales.radius m j) ⊆ closedBall (ones m) (Scales.radius m 0)

theorem radius_small (m j : ℕ) : Scales.radius m j ≤ 1 / 1000 :=
  (Scales.radius_antitone m (Nat.zero_le j)).trans (Scales.radius_zero_small m)

theorem sigma_small (m j : ℕ) : Scales.sigma m j ≤ 1 / 1000 :=
  (Scales.sigma_le_radius m j).trans (radius_small m j)

theorem radius_eq_sigma (m j : ℕ) : Scales.radius m j = 2 ^ (m + 6) * Scales.sigma m j := by
  unfold Scales.radius Scales.sigma
  rw [← Scales.tw_natCast, ← Scales.tw_add]
  congr 1
  push_cast
  ring

theorem safe_coord {j : ℕ} {c : Sp m} (hc : SafeParent m j c) (i : Fin (m + 2)) :
    |c i - 1| ≤ 1 / 1000 := by
  have h1 := coord_le_dist c (ones m) i
  have h2 : dist c (ones m) ≤ Scales.radius m 0 :=
    hc (mem_closedBall_self (Scales.radius_pos m j).le)
  have h3 := Scales.radius_zero_small m
  have he : ones m i = 1 := by simp [ones]
  rw [he] at h1
  linarith

theorem safe_ratio {j : ℕ} {c : Sp m} (hc : SafeParent m j c) (i : Fin (m + 2)) :
    997 / 1000 ≤ c i / c 0 ∧ c i / c 0 ≤ 1003 / 1000 := by
  have h0 := abs_le.mp (safe_coord hc 0)
  have hi := abs_le.mp (safe_coord hc i)
  have hpos : 0 < c 0 := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]; linarith

/-! ### The ray cloud -/

/-- Lower and upper slope windows `c / c 0 ∓ σ`. -/
def lo (m j : ℕ) (c : Sp m) : Fin (m + 2) → ℝ := fun i => c i / c 0 - Scales.sigma m j
def hi (m j : ℕ) (c : Sp m) : Fin (m + 2) → ℝ := fun i => c i / c 0 + Scales.sigma m j

theorem lo_nonneg {j : ℕ} {c : Sp m} (hc : SafeParent m j c) (i : Fin (m + 2)) :
    0 ≤ lo m j c i := by
  have h1 := (safe_ratio hc i).1
  have h2 := sigma_small m j
  unfold lo
  linarith

theorem hi_le_two {j : ℕ} {c : Sp m} (hc : SafeParent m j c) (i : Fin (m + 2)) :
    hi m j c i ≤ 2 := by
  have h1 := (safe_ratio hc i).2
  have h2 := sigma_small m j
  unfold hi
  linarith

theorem lo_le_hi (m j : ℕ) (c : Sp m) (i : Fin (m + 2)) : lo m j c i ≤ hi m j c i := by
  have := Scales.sigma_pos m j
  unfold lo hi
  linarith

theorem hi_sub_lo (m j : ℕ) (c : Sp m) (i : Fin (m + 2)) :
    hi m j c i - lo m j c i = 2 * Scales.sigma m j := by
  unfold lo hi
  ring

/-- The ray point `t ζ`. -/
def rayPoint (t : ℝ) (ζ : Fin (m + 2) → ℚ) : Sp m := vec fun i => t * (ζ i : ℝ)

theorem rayPoint_apply (t : ℝ) (ζ : Fin (m + 2) → ℚ) (i : Fin (m + 2)) :
    rayPoint t ζ i = t * (ζ i : ℝ) := rfl

/-- The directions of the ray cloud. -/
abbrev rayDirs (m j : ℕ) (c : Sp m) : Finset (Fin (m + 2) → ℚ) :=
  dirs m (Scales.Q m j) (lo m j c) (hi m j c)

/-- The radial parameters of the ray cloud. -/
abbrev radii (m j : ℕ) (c : Sp m) : Finset ℝ :=
  radialProgression (c 0) (Scales.radius m (j + 1)) (Scales.K m j)

/-- The full ray cloud. -/
def rayCloud (m j : ℕ) (c : Sp m) : Finset (Sp m) :=
  (radii m j c ×ˢ rayDirs m j c).image (fun p => rayPoint p.1 p.2)

theorem mem_rayCloud {j : ℕ} {c y : Sp m} :
    y ∈ rayCloud m j c ↔ ∃ t ∈ radii m j c, ∃ ζ ∈ rayDirs m j c, rayPoint t ζ = y := by
  simp only [rayCloud, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨t, ζ, ⟨ht, hζ⟩, rfl⟩
    exact ⟨t, ht, ζ, hζ, rfl⟩
  · rintro ⟨t, ht, ζ, hζ, rfl⟩
    exact ⟨t, ζ, ⟨ht, hζ⟩, rfl⟩

theorem rayDirs_window {j : ℕ} {c : Sp m} (hc : SafeParent m j c)
    {ζ : Fin (m + 2) → ℚ} (hζ : ζ ∈ rayDirs m j c) :
    ζ 0 = 1 ∧ ∀ i, |(ζ i : ℝ) - c i / c 0| ≤ Scales.sigma m j := by
  obtain ⟨h0, hw⟩ := dirs_window (fun i _ => lo_nonneg hc i) (fun i _ => lo_le_hi m j c i) hζ
  refine ⟨h0, fun i => ?_⟩
  by_cases hi0 : i = 0
  · subst hi0
    have hc0 : c 0 ≠ 0 := by
      have := abs_le.mp (safe_coord hc 0)
      intro h
      rw [h] at this
      linarith [this.1]
    rw [h0, Rat.cast_one, div_self hc0, sub_self, abs_zero]
    exact (Scales.sigma_pos m j).le
  · obtain ⟨h1, h2⟩ := hw i hi0
    unfold lo at h1
    unfold hi at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem radial_close {j : ℕ} {c : Sp m} {t : ℝ} (ht : t ∈ radii m j c) :
    |t - c 0| ≤ Scales.sigma m j := by
  have hd := radialProgression_displacement (Scales.radius_pos m (j + 1)).le ht
  rwa [Scales.radial_span] at hd

theorem radial_pos {j : ℕ} {c : Sp m} (hc : SafeParent m j c) {t : ℝ}
    (ht : t ∈ radii m j c) : 0 < t := by
  have h1 := abs_le.mp (radial_close ht)
  have h2 := abs_le.mp (safe_coord hc 0)
  have h3 := sigma_small m j
  linarith

theorem rayPoint_coord_close {j : ℕ} {c : Sp m} (hc : SafeParent m j c) {t : ℝ}
    {ζ : Fin (m + 2) → ℚ} (ht : t ∈ radii m j c) (hζ : ζ ∈ rayDirs m j c)
    (i : Fin (m + 2)) :
    |rayPoint t ζ i - c i| ≤ 3 * Scales.sigma m j := by
  have hwi := (rayDirs_window hc hζ).2 i
  have hd := radial_close ht
  have hr := safe_ratio hc i
  have hc0 := abs_le.mp (safe_coord hc 0)
  have hσ := sigma_small m j
  have hσp := Scales.sigma_pos m j
  have hw := abs_le.mp hwi
  have hζi : |(ζ i : ℝ)| ≤ 1004 / 1000 :=
    abs_le.mpr ⟨by linarith [hw.1, hr.1], by linarith [hw.2, hr.2]⟩
  have hc0pos : 0 < c 0 := by linarith
  have hcc : c 0 * (c i / c 0) = c i := by
    rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hc0pos.ne'
  have hid : rayPoint t ζ i - c i =
      (t - c 0) * (ζ i : ℝ) + c 0 * ((ζ i : ℝ) - c i / c 0) := by
    rw [rayPoint_apply]
    linear_combination hcc
  rw [hid]
  have hc0abs : |c 0| ≤ 1001 / 1000 := by rw [abs_of_pos hc0pos]; linarith
  have e1 := mul_le_mul hd hζi (abs_nonneg _) hσp.le
  have e2 := mul_le_mul hc0abs hwi (abs_nonneg _) (by norm_num)
  calc |(t - c 0) * (ζ i : ℝ) + c 0 * ((ζ i : ℝ) - c i / c 0)|
      ≤ |(t - c 0) * (ζ i : ℝ)| + |c 0 * ((ζ i : ℝ) - c i / c 0)| := abs_add_le _ _
    _ = |t - c 0| * |(ζ i : ℝ)| + |c 0| * |(ζ i : ℝ) - c i / c 0| := by
      rw [abs_mul, abs_mul]
    _ ≤ 3 * Scales.sigma m j := by linarith

theorem rayCloud_box {j : ℕ} {c : Sp m} (hc : SafeParent m j c) {y : Sp m}
    (hy : y ∈ rayCloud m j c) (i : Fin (m + 2)) : |y i - 1| ≤ 1 / 100 := by
  obtain ⟨t, ht, ζ, hζ, rfl⟩ := mem_rayCloud.mp hy
  have h1 := rayPoint_coord_close hc ht hζ i
  have h2 := safe_coord hc i
  have h3 := sigma_small m j
  have h4 := abs_sub_le (rayPoint t ζ i) (c i) 1
  linarith

theorem rayCloud_close {j : ℕ} {c : Sp m} (hc : SafeParent m j c) {y : Sp m}
    (hy : y ∈ rayCloud m j c) : dist y c ≤ Scales.radius m j / 4 := by
  obtain ⟨t, ht, ζ, hζ, rfl⟩ := mem_rayCloud.mp hy
  have hd := dist_le_of_coords (x := rayPoint t ζ) (y := c) (A := 3 * Scales.sigma m j)
    (fun i => rayPoint_coord_close hc ht hζ i)
  have hs := Scales.sigma_mul_le m j
  have hσ := Scales.sigma_pos m j
  linarith

theorem rayPoint_div {j : ℕ} {c : Sp m} (hc : SafeParent m j c) {t : ℝ}
    {ζ : Fin (m + 2) → ℚ} (ht : t ∈ radii m j c) (hζ : ζ ∈ rayDirs m j c)
    (i : Fin (m + 2)) : rayPoint t ζ i / rayPoint t ζ 0 = (ζ i : ℝ) := by
  have htne := (radial_pos hc ht).ne'
  rw [rayPoint_apply, rayPoint_apply, (rayDirs_window hc hζ).1, Rat.cast_one, mul_one,
    mul_div_cancel_left₀ _ htne]

theorem rayCloud_separated {j : ℕ} {c : Sp m} (hc : SafeParent m j c) {x y : Sp m}
    (hx : x ∈ rayCloud m j c) (hy : y ∈ rayCloud m j c) (hne : x ≠ y) :
    4 * Scales.radius m (j + 1) ≤ dist x y := by
  obtain ⟨t, ht, ζ, hζ, rfl⟩ := mem_rayCloud.mp hx
  obtain ⟨t', ht', ζ', hζ', rfl⟩ := mem_rayCloud.mp hy
  have h0 := (rayDirs_window hc hζ).1
  have h0' := (rayDirs_window hc hζ').1
  by_cases htt : t = t'
  · subst htt
    have hζζ : ζ ≠ ζ' := by rintro rfl; exact hne rfl
    obtain ⟨i, hi⟩ := dirs_separated (Scales.Q_ge_one m j) hζ hζ' hζζ
    have hd := coord_le_dist (rayPoint t ζ) (rayPoint t ζ') i
    rw [rayPoint_apply, rayPoint_apply, ← mul_sub, abs_mul] at hd
    have htpos := radial_pos hc ht
    rw [abs_of_pos htpos] at hd
    have hsp := Scales.ray_spacing m j
    have hQ : 0 < (Scales.Q m j : ℝ) ^ 2 := by
      have : (0 : ℝ) < Scales.Q m j := by exact_mod_cast Scales.Q_pos m j
      positivity
    have ht1 := abs_le.mp (radial_close ht)
    have hc0 := abs_le.mp (safe_coord hc 0)
    have hσ := sigma_small m j
    have h1 : 4 * Scales.radius m (j + 1) ≤ t * (1 / (Scales.Q m j : ℝ) ^ 2) := by
      rw [mul_one_div, le_div_iff₀ hQ]
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left hi htpos.le
    linarith
  · have hsp := radialProgression_spacing (Scales.radius_pos m (j + 1)) ht ht' htt
    have hd := coord_le_dist (rayPoint t ζ) (rayPoint t' ζ') 0
    rw [rayPoint_apply, rayPoint_apply, h0, h0', Rat.cast_one, mul_one, mul_one] at hd
    linarith

theorem rayCloud_card {j : ℕ} {c : Sp m} (hc : SafeParent m j c) :
    (rayCloud m j c).card = (2 * Scales.K m j + 1) * (rayDirs m j c).card := by
  rw [rayCloud, Finset.card_image_of_injOn, Finset.card_product,
    radialProgression_card _ (Scales.radius_pos m (j + 1)).ne']
  rintro ⟨t, ζ⟩ hp ⟨t', ζ'⟩ hp' he
  simp only [Finset.mem_coe, Finset.mem_product] at hp hp'
  dsimp only at he
  have h0 := (rayDirs_window hc hp.2).1
  have h0' := (rayDirs_window hc hp'.2).1
  have htt : t = t' := by
    have h1 := congrArg (fun y : Sp m => y 0) he
    simpa only [rayPoint_apply, h0, h0', Rat.cast_one, mul_one] using h1
  subst htt
  have htpos := radial_pos hc hp.1
  have hζ : ζ = ζ' := by
    funext i
    have h1 := congrArg (fun y : Sp m => y i) he
    simp only [rayPoint_apply] at h1
    exact_mod_cast mul_left_cancel₀ htpos.ne' h1
  rw [hζ]

theorem M_le_rayCloud_card {j : ℕ} {c : Sp m} (hc : SafeParent m j c) :
    Scales.M m j ≤ (rayCloud m j c).card := by
  have hlow := dirs_card_lower (m := m) (Q := Scales.Q m j) (a := lo m j c) (b := hi m j c)
    (u := 2 * Scales.sigma m j) (Scales.Q_ge_one m j) (Scales.eight_dvd_Q m j)
    (fun i _ => lo_nonneg hc i) (fun i _ => hi_le_two hc i) (fun i _ => hi_sub_lo m j c i)
    (Scales.two_sigma_le m j) (Scales.farey_admissible m j)
  have hK : (0 : ℝ) ≤ 2 * Scales.K m j + 1 := by positivity
  have h := (Scales.ray_count m j).trans (mul_le_mul_of_nonneg_left hlow hK)
  rw [rayCloud_card hc]
  exact_mod_cast h

/-- Local count of the ray cloud: radial term times the direction count. -/
theorem rayCloud_count {j : ℕ} {c : Sp m} (hc : SafeParent m j c) (z : Sp m) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρs : ρ ≤ 1 / 100) :
    (((rayCloud m j c).filter (fun y => dist y z ≤ ρ)).card : ℝ) ≤
      (1 + ρ / Scales.radius m (j + 1)) * ((1 + (Scales.Q m j : ℝ) ^ 2 * (12 * ρ)) *
        (1 + (Scales.Q m j : ℝ) * (12 * ρ)) ^ m) := by
  set C := (rayCloud m j c).filter (fun y => dist y z ≤ ρ) with hCdef
  have hR := Scales.radius_pos m (j + 1)
  rcases C.eq_empty_or_nonempty with hC | ⟨y0, hy0⟩
  · rw [hC, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hy0R, hy0d⟩ := Finset.mem_filter.mp hy0
  obtain ⟨t0, ht0, ζ0, hζ0, rfl⟩ := mem_rayCloud.mp hy0R
  set T := (radii m j c).filter (fun t => |t - t0| ≤ 2 * ρ) with hT
  set cc : Fin (m + 2) → ℝ := fun i => (ζ0 i : ℝ) - 6 * ρ with hcc
  set D := (rayDirs m j c).filter (fun ζ => ∀ i, i ≠ 0 →
      cc i ≤ (ζ i : ℝ) ∧ (ζ i : ℝ) ≤ cc i + 12 * ρ) with hD
  have hsub : C ⊆ (T ×ˢ D).image (fun p => rayPoint p.1 p.2) := by
    intro y hy
    obtain ⟨hyR, hyd⟩ := Finset.mem_filter.mp hy
    obtain ⟨t, ht, ζ, hζ, rfl⟩ := mem_rayCloud.mp hyR
    have hdist : dist (rayPoint t ζ) (rayPoint t0 ζ0) ≤ 2 * ρ := by
      have h1 := dist_triangle (rayPoint t ζ) z (rayPoint t0 ζ0)
      rw [dist_comm z] at h1
      linarith
    refine Finset.mem_image.mpr ⟨(t, ζ), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · refine Finset.mem_filter.mpr ⟨ht, ?_⟩
      have h := coord_le_dist (rayPoint t ζ) (rayPoint t0 ζ0) 0
      rw [rayPoint_apply, rayPoint_apply, (rayDirs_window hc hζ).1,
        (rayDirs_window hc hζ0).1, Rat.cast_one, mul_one, mul_one] at h
      linarith
    · refine Finset.mem_filter.mpr ⟨hζ, fun i _ => ?_⟩
      have hl := ratio_lipschitz (rayCloud_box hc hyR) (rayCloud_box hc hy0R) i
      rw [rayPoint_div hc ht hζ, rayPoint_div hc ht0 hζ0] at hl
      have h1 := abs_le.mp hl
      simp only [hcc]
      constructor <;> linarith [h1.1, h1.2]
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_product] at hcard
  have hTc : (T.card : ℝ) ≤ 1 + ρ / Scales.radius m (j + 1) := by
    have hi := separated_card_le T (a := t0 - 2 * ρ) (b := t0 + 2 * ρ)
      (ε := 4 * Scales.radius m (j + 1)) (by positivity) (by linarith)
      (fun x hx => by
        have h1 := abs_le.mp (Finset.mem_filter.mp hx).2
        constructor <;> linarith [h1.1, h1.2])
      (fun x hx y hy hxy => radialProgression_spacing hR (Finset.mem_filter.mp hx).1
        (Finset.mem_filter.mp hy).1 hxy)
    calc (T.card : ℝ) ≤ 1 + (t0 + 2 * ρ - (t0 - 2 * ρ)) / (4 * Scales.radius m (j + 1)) := hi
      _ = 1 + ρ / Scales.radius m (j + 1) := by
        rw [show t0 + 2 * ρ - (t0 - 2 * ρ) = 4 * ρ by ring,
          mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
  have hDc : (D.card : ℝ) ≤ (1 + (Scales.Q m j : ℝ) ^ 2 * (12 * ρ)) *
      (1 + (Scales.Q m j : ℝ) * (12 * ρ)) ^ m := by
    refine dirs_local_count (Scales.Q_ge_one m j) cc ?_ ?_
    · positivity
    intro i _
    have hw := abs_le.mp ((rayDirs_window hc hζ0).2 i)
    have hr := safe_ratio hc i
    have hσ := sigma_small m j
    simp only [hcc]
    linarith [hw.1]
  have hcr : (C.card : ℝ) ≤ (T.card : ℝ) * (D.card : ℝ) := by exact_mod_cast hcard
  exact hcr.trans (mul_le_mul hTc hDc (Nat.cast_nonneg _) (by positivity))

/-- A selected ray cloud with exactly `M` points. -/
theorem exists_selectedRays {j : ℕ} {c : Sp m} (hc : SafeParent m j c) :
    ∃ S : Finset (Sp m), S ⊆ rayCloud m j c ∧ S.card = Scales.M m j :=
  Finset.exists_subset_card_eq (M_le_rayCloud_card hc)

def selectedRays (m j : ℕ) (c : Sp m) (hc : SafeParent m j c) : Finset (Sp m) :=
  Classical.choose (exists_selectedRays hc)

theorem selectedRays_spec (m j : ℕ) (c : Sp m) (hc : SafeParent m j c) :
    selectedRays m j c hc ⊆ rayCloud m j c ∧ (selectedRays m j c hc).card = Scales.M m j :=
  Classical.choose_spec (exists_selectedRays hc)

/-! ### The grid cloud -/

/-- The grid step `σ / N`. -/
def gridStep (m j : ℕ) : ℝ := Scales.sigma m j / Scales.N m j

theorem gridStep_pos (m j : ℕ) : 0 < gridStep m j :=
  div_pos (Scales.sigma_pos m j) (by exact_mod_cast Scales.N_pos m j)

/-- The corner of the centred grid. -/
def gridOffset (m j : ℕ) (c : Sp m) : Sp m :=
  vec fun k => c k - gridStep m j * (((Scales.N m j : ℝ) - 1) / 2)

/-- The grid point with integer coordinates `i`. -/
def gridPoint (m j : ℕ) (c : Sp m) (i : Fin (m + 2) → Fin (Scales.N m j)) : Sp m :=
  gridOffset m j c + gridStep m j • vec (fun k => ((i k : ℕ) : ℝ))

theorem gridPoint_apply (m j : ℕ) (c : Sp m) (i : Fin (m + 2) → Fin (Scales.N m j))
    (k : Fin (m + 2)) :
    gridPoint m j c i k =
      (c k - gridStep m j * (((Scales.N m j : ℝ) - 1) / 2)) + gridStep m j * ((i k : ℕ) : ℝ) := by
  simp only [gridPoint, gridOffset, PiLp.add_apply, PiLp.smul_apply, vec_apply, smul_eq_mul]

def gridCloud (m j : ℕ) (c : Sp m) : Finset (Sp m) := Finset.univ.image (gridPoint m j c)

theorem gridPoint_injective (m j : ℕ) (c : Sp m) : Function.Injective (gridPoint m j c) := by
  intro i i' he
  funext k
  have h1 := congrArg (fun y : Sp m => y k) he
  simp only [gridPoint_apply] at h1
  have h2 : ((i k : ℕ) : ℝ) = ((i' k : ℕ) : ℝ) :=
    mul_left_cancel₀ (gridStep_pos m j).ne' ((add_right_inj _).mp h1)
  exact Fin.ext (by exact_mod_cast h2)

theorem gridCloud_card (m j : ℕ) (c : Sp m) : (gridCloud m j c).card = Scales.M m j := by
  rw [gridCloud, Finset.card_image_of_injective _ (gridPoint_injective m j c), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Scales.M_eq]

theorem gridPoint_coord_close (m j : ℕ) (c : Sp m) (i : Fin (m + 2) → Fin (Scales.N m j))
    (k : Fin (m + 2)) : |gridPoint m j c i k - c k| ≤ Scales.sigma m j / 2 := by
  have hb := centered_index_bound (Scales.N_pos m j) (i k)
  have hh := gridStep_pos m j
  have hN : 0 < (Scales.N m j : ℝ) := by exact_mod_cast Scales.N_pos m j
  have he : gridPoint m j c i k - c k =
      gridStep m j * (((i k : ℕ) : ℝ) - ((Scales.N m j : ℝ) - 1) / 2) := by
    rw [gridPoint_apply]; ring
  rw [he, abs_mul, abs_of_pos hh]
  calc gridStep m j * |((i k : ℕ) : ℝ) - ((Scales.N m j : ℝ) - 1) / 2|
      ≤ gridStep m j * ((Scales.N m j : ℝ) / 2) := mul_le_mul_of_nonneg_left hb hh.le
    _ = Scales.sigma m j / 2 := by
      unfold gridStep
      rw [div_mul_div_comm, mul_comm (Scales.sigma m j), mul_div_mul_left _ _ hN.ne']

theorem gridCloud_close (m j : ℕ) (c : Sp m) {y : Sp m} (hy : y ∈ gridCloud m j c) :
    dist y c ≤ Scales.radius m j / 4 := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
  have hd := dist_le_of_coords (x := gridPoint m j c i) (y := c)
    (A := Scales.sigma m j / 2) (fun k => gridPoint_coord_close m j c i k)
  have hs := Scales.sigma_mul_le m j
  have hσ := Scales.sigma_pos m j
  have hmσ : 0 ≤ (m : ℝ) * Scales.sigma m j := by positivity
  linarith

theorem gridCloud_separated (m j : ℕ) (c : Sp m) {x y : Sp m} (hx : x ∈ gridCloud m j c)
    (hy : y ∈ gridCloud m j c) (hne : x ≠ y) : 4 * Scales.radius m (j + 1) ≤ dist x y := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨i', -, rfl⟩ := Finset.mem_image.mp hy
  have hii : i ≠ i' := fun h => hne (by rw [h])
  obtain ⟨k, hk⟩ : ∃ k, i k ≠ i' k := by
    by_contra h
    push Not at h
    exact hii (funext h)
  have hd := coord_le_dist (gridPoint m j c i) (gridPoint m j c i') k
  have he : gridPoint m j c i k - gridPoint m j c i' k =
      gridStep m j * (((i k : ℕ) : ℝ) - ((i' k : ℕ) : ℝ)) := by
    rw [gridPoint_apply, gridPoint_apply]; ring
  rw [he, abs_mul, abs_of_pos (gridStep_pos m j)] at hd
  have hsp := nat_spacing (i := (i k : ℕ)) (j := (i' k : ℕ)) (fun h => hk (Fin.ext h))
  have hg : 4 * Scales.radius m (j + 1) ≤ gridStep m j := Scales.grid_spacing m j
  have h3 : gridStep m j ≤ gridStep m j * |((i k : ℕ) : ℝ) - ((i' k : ℕ) : ℝ)| :=
    le_mul_of_one_le_right (gridStep_pos m j).le hsp
  linarith

/-- Local count of the grid: one arithmetic progression per coordinate. -/
theorem gridCloud_count (m j : ℕ) (c z : Sp m) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (((gridCloud m j c).filter (fun y => dist y z ≤ ρ)).card : ℝ) ≤
      (1 + 2 * ρ / gridStep m j) ^ (m + 2) := by
  have hh := gridStep_pos m j
  set v : Fin (m + 2) → ℝ := fun k => c k - gridStep m j * (((Scales.N m j : ℝ) - 1) / 2)
    with hv
  set I : Fin (m + 2) → Finset (Fin (Scales.N m j)) := fun k =>
    Finset.univ.filter (fun a : Fin (Scales.N m j) =>
      |v k + gridStep m j * ((a : ℕ) : ℝ) - z k| ≤ ρ) with hI
  have hsub : (gridCloud m j c).filter (fun y => dist y z ≤ ρ) ⊆
      (Fintype.piFinset I).image (gridPoint m j c) := by
    intro y hy
    obtain ⟨hyG, hyd⟩ := Finset.mem_filter.mp hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hyG
    refine Finset.mem_image.mpr ⟨i, Fintype.mem_piFinset.mpr fun k => ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h1 := (coord_le_dist (gridPoint m j c i) z k).trans hyd
    rw [gridPoint_apply] at h1
    exact h1
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Fintype.card_piFinset] at hcard
  have hcard' : (((gridCloud m j c).filter (fun y => dist y z ≤ ρ)).card : ℝ) ≤
      ∏ k, ((I k).card : ℝ) := by exact_mod_cast hcard
  refine hcard'.trans ?_
  calc ∏ k, ((I k).card : ℝ) ≤ ∏ _k : Fin (m + 2), (1 + 2 * ρ / gridStep m j) :=
        Finset.prod_le_prod₀ (fun k _ => Nat.cast_nonneg _)
          (fun k _ => index_count hh (v k) (z k) ρ hρ)
    _ = (1 + 2 * ρ / gridStep m j) ^ (m + 2) := by simp

/-! ### Local counts normalised between the two radii -/

/-- The constant of the normalised local count. -/
def Kc (m : ℕ) : ℝ := 3 * 25 ^ (m + 1) * 2 ^ ((m + 2) * Scales.c0 m)

theorem two_pow_le_Kc {k : ℕ} (hk : k ≤ (m + 2) * Scales.c0 m) : (2 : ℝ) ^ k ≤ Kc m := by
  unfold Kc
  have h1 : (2 : ℝ) ^ k ≤ 2 ^ ((m + 2) * Scales.c0 m) := pow_le_pow_right₀ (by norm_num) hk
  have h2 : (1 : ℝ) ≤ 3 * 25 ^ (m + 1) := by
    have : (1 : ℝ) ≤ 25 ^ (m + 1) := one_le_pow₀ (by norm_num)
    linarith
  have h3 : (0 : ℝ) ≤ 2 ^ ((m + 2) * Scales.c0 m) := by positivity
  nlinarith

theorem gridCloud_frostman (m j : ℕ) (c z : Sp m) (t : ℝ) {ρ : ℝ}
    (h1 : 2 * Scales.radius m (j + 1) ≤ ρ) (h2 : ρ ≤ 2 * Scales.radius m j) :
    (((gridCloud m j c).filter (fun y => dist y z ≤ ρ)).card : ℝ) ≤
      (ρ / (2 * Scales.radius m (j + 1))) ^ t * Kc m +
        (ρ / (2 * Scales.radius m j)) ^ t * (Kc m * Scales.M m j) := by
  have hr' := Scales.radius_pos m (j + 1)
  have hR := Scales.radius_pos m j
  have hh := gridStep_pos m j
  have hρ : 0 ≤ ρ := by linarith
  set p : ℝ[X] := (1 + C (2 / gridStep m j) * X) ^ (m + 2) with hp
  have hpn : NonnegCoeffs p := nonnegCoeffs_pow (nonnegCoeffs_linear (by positivity)) _
  have hev : ∀ x, p.eval x = (1 + 2 / gridStep m j * x) ^ (m + 2) := by
    intro x; simp [hp]
  have hcount := gridCloud_count m j c z hρ
  have hcount' : (((gridCloud m j c).filter (fun y => dist y z ≤ ρ)).card : ℝ) ≤ p.eval ρ := by
    calc _ ≤ (1 + 2 * ρ / gridStep m j) ^ (m + 2) := hcount
      _ = p.eval ρ := by rw [hev]; ring
  refine hcount'.trans (eval_le_of_endpoints hpn t (by positivity) h1 h2 ?_ ?_)
  · -- at `2 r'`: each factor is at most `2`
    rw [hev]
    have hg : 4 * Scales.radius m (j + 1) ≤ gridStep m j := Scales.grid_spacing m j
    have hb : 1 + 2 / gridStep m j * (2 * Scales.radius m (j + 1)) ≤ 2 := by
      rw [show 2 / gridStep m j * (2 * Scales.radius m (j + 1)) =
        (4 * Scales.radius m (j + 1)) / gridStep m j by ring]
      have : (4 * Scales.radius m (j + 1)) / gridStep m j ≤ 1 := (div_le_one hh).mpr hg
      linarith
    calc (1 + 2 / gridStep m j * (2 * Scales.radius m (j + 1))) ^ (m + 2) ≤ 2 ^ (m + 2) :=
          pow_le_pow_left₀ (by positivity) hb _
      _ ≤ Kc m := two_pow_le_Kc (Nat.le_mul_of_pos_right _ (by unfold Scales.c0; omega))
  · -- at `2 R`: `(1 + 2^(m+8) N)^(m+2) ≤ 2^((m+2)(m+9)) M`
    rw [hev]
    have hN : (1 : ℝ) ≤ Scales.N m j := by exact_mod_cast Scales.N_pos m j
    have hstep : 2 / gridStep m j * (2 * Scales.radius m j) = 2 ^ (m + 8) * Scales.N m j := by
      unfold gridStep
      rw [radius_eq_sigma]
      have hσ := (Scales.sigma_pos m j).ne'
      have hN0 : (Scales.N m j : ℝ) ≠ 0 := by positivity
      field_simp <;> ring
    have hb : 1 + 2 / gridStep m j * (2 * Scales.radius m j) ≤ 2 ^ (m + 9) * Scales.N m j := by
      rw [hstep]
      have h28 : (1 : ℝ) ≤ 2 ^ (m + 8) := one_le_pow₀ (by norm_num)
      have : (2 : ℝ) ^ (m + 9) = 2 * 2 ^ (m + 8) := by ring
      rw [this]
      nlinarith
    have hM : (Scales.M m j : ℝ) = (Scales.N m j : ℝ) ^ (m + 2) := by
      exact_mod_cast Scales.M_eq m j
    calc (1 + 2 / gridStep m j * (2 * Scales.radius m j)) ^ (m + 2)
        ≤ (2 ^ (m + 9) * Scales.N m j) ^ (m + 2) := pow_le_pow_left₀ (by positivity) hb _
      _ = 2 ^ ((m + 9) * (m + 2)) * Scales.M m j := by rw [hM, mul_pow, ← pow_mul]
      _ ≤ Kc m * Scales.M m j := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply two_pow_le_Kc
          unfold Scales.c0
          nlinarith

theorem rayCloud_frostman {j : ℕ} {c : Sp m} (hc : SafeParent m j c) (z : Sp m) (t : ℝ)
    {ρ : ℝ} (h1 : 2 * Scales.radius m (j + 1) ≤ ρ) (h2 : ρ ≤ 2 * Scales.radius m j) :
    (((rayCloud m j c).filter (fun y => dist y z ≤ ρ)).card : ℝ) ≤
      (ρ / (2 * Scales.radius m (j + 1))) ^ t * Kc m +
        (ρ / (2 * Scales.radius m j)) ^ t * (Kc m * Scales.M m j) := by
  have hr' := Scales.radius_pos m (j + 1)
  have hR := Scales.radius_pos m j
  have hρ : 0 ≤ ρ := by linarith
  have hρs : ρ ≤ 1 / 100 := by have := radius_small m j; linarith
  have hQ1 : (1 : ℝ) ≤ (Scales.Q m j : ℝ) := by exact_mod_cast Scales.Q_ge_one m j
  have hQQ : (Scales.Q m j : ℝ) ≤ (Scales.Q m j : ℝ) ^ 2 := by nlinarith
  set p : ℝ[X] := (1 + C (1 / Scales.radius m (j + 1)) * X) *
      ((1 + C (12 * (Scales.Q m j : ℝ) ^ 2) * X) * (1 + C (12 * (Scales.Q m j : ℝ)) * X) ^ m)
    with hp
  have hpn : NonnegCoeffs p :=
    nonnegCoeffs_mul (nonnegCoeffs_linear (by positivity))
      (nonnegCoeffs_mul (nonnegCoeffs_linear (by positivity))
        (nonnegCoeffs_pow (nonnegCoeffs_linear (by positivity)) _))
  have hev : ∀ x, p.eval x = (1 + 1 / Scales.radius m (j + 1) * x) *
      ((1 + 12 * (Scales.Q m j : ℝ) ^ 2 * x) * (1 + 12 * (Scales.Q m j : ℝ) * x) ^ m) := by
    intro x; simp [hp]
  have hcount := rayCloud_count hc z hρ hρs
  have hcount' : (((rayCloud m j c).filter (fun y => dist y z ≤ ρ)).card : ℝ) ≤ p.eval ρ := by
    calc _ ≤ _ := hcount
      _ = p.eval ρ := by rw [hev]; ring
  refine hcount'.trans (eval_le_of_endpoints hpn t (by positivity) h1 h2 ?_ ?_)
  · rw [hev]
    have hsp := Scales.ray_spacing m j
    have hQr : (Scales.Q m j : ℝ) * Scales.radius m (j + 1) ≤
        (Scales.Q m j : ℝ) ^ 2 * Scales.radius m (j + 1) :=
      mul_le_mul_of_nonneg_right hQQ hr'.le
    have e1 : 1 + 1 / Scales.radius m (j + 1) * (2 * Scales.radius m (j + 1)) = 3 := by
      field_simp <;> ring
    have e2 : 1 + 12 * (Scales.Q m j : ℝ) ^ 2 * (2 * Scales.radius m (j + 1)) ≤ 3 := by
      nlinarith
    have e3 : 1 + 12 * (Scales.Q m j : ℝ) * (2 * Scales.radius m (j + 1)) ≤ 3 := by
      nlinarith
    rw [e1]
    calc 3 * ((1 + 12 * (Scales.Q m j : ℝ) ^ 2 * (2 * Scales.radius m (j + 1))) *
          (1 + 12 * (Scales.Q m j : ℝ) * (2 * Scales.radius m (j + 1))) ^ m)
        ≤ 3 * (3 * 3 ^ m) := by gcongr
      _ = 3 * 3 ^ (m + 1) := by ring
      _ ≤ 3 * 25 ^ (m + 1) := by gcongr <;> norm_num
      _ ≤ Kc m := by
          unfold Kc
          have : (1 : ℝ) ≤ 2 ^ ((m + 2) * Scales.c0 m) := one_le_pow₀ (by norm_num)
          have h25 : (0 : ℝ) ≤ 3 * 25 ^ (m + 1) := by positivity
          nlinarith
  · rw [hev]
    have hRr : Scales.radius m (j + 1) ≤ Scales.radius m j := by
      have := Scales.radius_half m j; linarith
    have hRQ : 1 ≤ Scales.radius m j * (Scales.Q m j : ℝ) := Scales.RQ_ge_one m j
    have hRQ2 : Scales.radius m j * (Scales.Q m j : ℝ) ≤
        Scales.radius m j * (Scales.Q m j : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hQQ hR.le
    have f1 : 1 + 1 / Scales.radius m (j + 1) * (2 * Scales.radius m j) ≤
        3 * (Scales.radius m j / Scales.radius m (j + 1)) := by
      have h3 : 1 ≤ Scales.radius m j / Scales.radius m (j + 1) := (one_le_div hr').mpr hRr
      have e : 1 / Scales.radius m (j + 1) * (2 * Scales.radius m j) =
          2 * (Scales.radius m j / Scales.radius m (j + 1)) := by ring
      rw [e]; linarith
    have f2 : 1 + 12 * (Scales.Q m j : ℝ) ^ 2 * (2 * Scales.radius m j) ≤
        25 * ((Scales.Q m j : ℝ) ^ 2 * Scales.radius m j) := by nlinarith
    have f3 : 1 + 12 * (Scales.Q m j : ℝ) * (2 * Scales.radius m j) ≤
        25 * ((Scales.Q m j : ℝ) * Scales.radius m j) := by nlinarith
    have harea := Scales.area_identity m j
    calc (1 + 1 / Scales.radius m (j + 1) * (2 * Scales.radius m j)) *
          ((1 + 12 * (Scales.Q m j : ℝ) ^ 2 * (2 * Scales.radius m j)) *
            (1 + 12 * (Scales.Q m j : ℝ) * (2 * Scales.radius m j)) ^ m)
        ≤ (3 * (Scales.radius m j / Scales.radius m (j + 1))) *
          ((25 * ((Scales.Q m j : ℝ) ^ 2 * Scales.radius m j)) *
            (25 * ((Scales.Q m j : ℝ) * Scales.radius m j)) ^ m) := by
          gcongr
      _ = 3 * 25 ^ (m + 1) * ((Scales.Q m j : ℝ) ^ (m + 2) * Scales.radius m j ^ (m + 2)) /
            Scales.radius m (j + 1) := by ring
      _ = 3 * 25 ^ (m + 1) * (2 ^ ((m + 2) * Scales.c0 m) * Scales.M m j) *
            Scales.radius m (j + 1) / Scales.radius m (j + 1) := by rw [harea]; ring
      _ = Kc m * Scales.M m j := by
          rw [mul_div_cancel_right₀ _ hr'.ne']
          unfold Kc
          ring

/-! ### Selected clouds -/

def selectedCloud (m j : ℕ) (c : Sp m) (hc : SafeParent m j c) (a : Bool) : Finset (Sp m) :=
  if a then selectedRays m j c hc else gridCloud m j c

theorem selectedCloud_card (m j : ℕ) (c : Sp m) (hc : SafeParent m j c) (a : Bool) :
    (selectedCloud m j c hc a).card = Scales.M m j := by
  cases a
  · simp only [selectedCloud, Bool.false_eq_true, ↓reduceIte]
    exact gridCloud_card m j c
  · simp only [selectedCloud, ↓reduceIte]
    exact (selectedRays_spec m j c hc).2

/-- Label the selected centres by all binary words of length `ell`. -/
def wordEquiv (m j : ℕ) (c : Sp m) (hc : SafeParent m j c) (a : Bool) :
    (Fin (Scales.ell m j) → Bool) ≃ ↥(selectedCloud m j c hc a) :=
  Fintype.equivOfCardEq (by simp [selectedCloud_card, Scales.M])

def selectedChild (m j : ℕ) (c : Sp m) (hc : SafeParent m j c) (a : Bool)
    (u : Fin (Scales.ell m j) → Bool) : Sp m := (wordEquiv m j c hc a u).1

theorem selectedChild_mem (m j : ℕ) (c : Sp m) (hc : SafeParent m j c) (a : Bool)
    (u : Fin (Scales.ell m j) → Bool) :
    selectedChild m j c hc a u ∈ selectedCloud m j c hc a :=
  (wordEquiv m j c hc a u).2

theorem selectedChild_injective (m j : ℕ) (c : Sp m) (hc : SafeParent m j c) (a : Bool) :
    Function.Injective (selectedChild m j c hc a) := by
  intro u v huv
  exact (wordEquiv m j c hc a).injective (Subtype.ext huv)

theorem selectedCloud_sub {j : ℕ} {c : Sp m} {hc : SafeParent m j c} {a : Bool} {y : Sp m}
    (hy : y ∈ selectedCloud m j c hc a) :
    (a = false ∧ y ∈ gridCloud m j c) ∨ (a = true ∧ y ∈ rayCloud m j c) := by
  cases a
  · simp only [selectedCloud, Bool.false_eq_true, ↓reduceIte] at hy
    exact Or.inl ⟨rfl, hy⟩
  · simp only [selectedCloud, ↓reduceIte] at hy
    exact Or.inr ⟨rfl, (selectedRays_spec m j c hc).1 hy⟩

theorem selectedCloud_close {j : ℕ} {c : Sp m} (hc : SafeParent m j c) {a : Bool} {y : Sp m}
    (hy : y ∈ selectedCloud m j c hc a) : dist y c ≤ Scales.radius m j / 4 := by
  rcases selectedCloud_sub hy with ⟨-, h⟩ | ⟨-, h⟩
  · exact gridCloud_close m j c h
  · exact rayCloud_close hc h

theorem selectedCloud_separated {j : ℕ} {c : Sp m} (hc : SafeParent m j c) {a : Bool}
    {x y : Sp m} (hx : x ∈ selectedCloud m j c hc a) (hy : y ∈ selectedCloud m j c hc a)
    (hne : x ≠ y) : 4 * Scales.radius m (j + 1) ≤ dist x y := by
  cases a
  · simp only [selectedCloud, Bool.false_eq_true, ↓reduceIte] at hx hy
    exact gridCloud_separated m j c hx hy hne
  · simp only [selectedCloud, ↓reduceIte] at hx hy
    exact rayCloud_separated hc ((selectedRays_spec m j c hc).1 hx)
      ((selectedRays_spec m j c hc).1 hy) hne

/-- The normalised local count of the selected clouds. -/
theorem selectedCloud_count {j : ℕ} {c : Sp m} (hc : SafeParent m j c) (a : Bool) (z : Sp m)
    (t : ℝ) {ρ : ℝ} (h1 : 2 * Scales.radius m (j + 1) ≤ ρ) (h2 : ρ ≤ 2 * Scales.radius m j) :
    (((selectedCloud m j c hc a).filter (fun y => dist y z ≤ ρ)).card : ℝ) ≤
      (ρ / (2 * Scales.radius m (j + 1))) ^ t * Kc m +
        (ρ / (2 * Scales.radius m j)) ^ t * (Kc m * Scales.M m j) := by
  cases a
  · simp only [selectedCloud, Bool.false_eq_true, ↓reduceIte]
    exact gridCloud_frostman m j c z t h1 h2
  · simp only [selectedCloud, ↓reduceIte]
    have hsub : (selectedRays m j c hc).filter (fun y => dist y z ≤ ρ) ⊆
        (rayCloud m j c).filter (fun y => dist y z ≤ ρ) :=
      Finset.filter_subset_filter _ (selectedRays_spec m j c hc).1
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (rayCloud_frostman hc z t h1 h2)

/-! ### The recipe -/

theorem a_pos (m j : ℕ) : 1 ≤ Scales.a m j := by
  unfold Scales.a
  have h1 := Scales.e_ge m j
  have h2 := Scales.mu_pos m j
  have hX : 1 ≤ (m + 2) ^ 2 * Scales.mu m j := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h3 : 2 * (m + 2) ^ 2 * Scales.mu m j + 1 ≤ 3 * Scales.e m j := by nlinarith
  have h4 : 3 * Scales.e m j ≤ (m + 3) * Scales.e m j := Nat.mul_le_mul_right _ (by omega)
  omega

theorem ell_pos (m j : ℕ) : 1 ≤ Scales.ell m j := by
  unfold Scales.ell
  have := a_pos m j
  calc 1 ≤ Scales.a m j := this
    _ ≤ (m + 2) * Scales.a m j := Nat.le_mul_of_pos_left _ (by omega)

/-- The finite clouds instantiate the recursive construction. -/
def recipe (m : ℕ) : CloudRecipe (Sp m) where
  ell := Scales.ell m
  ell_pos := ell_pos m
  radius := Scales.radius m
  radius_pos := Scales.radius_pos m
  radius_half := Scales.radius_half m
  radius_zero := Scales.radius_tendsto_zero m
  origin := ones m
  kind := designatedKind (Scales.ell m)
  child := fun j c hc a u => selectedChild m j c hc a u
  child_close := fun j c hc a u => selectedCloud_close hc (selectedChild_mem m j c hc a u)
  child_separated := by
    intro j c hc a u v huv
    exact selectedCloud_separated hc (selectedChild_mem m j c hc a u)
      (selectedChild_mem m j c hc a v) (fun h => huv (selectedChild_injective m j c hc a h))

end DotProductSet
