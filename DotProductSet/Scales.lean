import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic

/-!
# Scales in dimension `n = m + 2`

All exponents are natural numbers. With `μ_j = P^(j²+1)`, `P = 16 n²`:
* radius `r_j = 2^(-ex_j)`, `ex_j = 2 n μ_j`; the transition exponent is
  `d_j = ex_(j+1) - ex_j = 2 n e_j`, `e_j = μ_(j+1) - μ_j`;
* grid side `N = 2^a`, `a = (n+1) e - 2 n² μ`, and `M = N^n = 2^ell`, so that
  `M δ^((n+1)/2) = R^(n²)` (the `R`-loss);
* slope bound `Q = 2^b`, `b = (n-1) e + c0 - 2(n² - n + 1) μ`, so that
  `Q^n R^n = 2^(n c0) M r_(j+1)`.
Every identity used later is an exact linear identity between these exponents.
-/

open Filter Finset
open scoped Topology

noncomputable section

namespace DotProductSet.Scales

variable (m : ℕ)

def P : ℕ := 16 * (m + 2) ^ 2
def mu (j : ℕ) : ℕ := P m ^ (j ^ 2 + 1)
def ex (j : ℕ) : ℕ := 2 * (m + 2) * mu m j
def e (j : ℕ) : ℕ := mu m (j + 1) - mu m j
def d (j : ℕ) : ℕ := 2 * (m + 2) * e m j
def c0 : ℕ := 2 * m + 20
def a (j : ℕ) : ℕ := (m + 3) * e m j - 2 * (m + 2) ^ 2 * mu m j
def b (j : ℕ) : ℕ := (m + 1) * e m j + c0 m - 2 * (m ^ 2 + 3 * m + 3) * mu m j
def ell (j : ℕ) : ℕ := (m + 2) * a m j
def kexp (j : ℕ) : ℕ := d m j - (m + 8)
def N (j : ℕ) : ℕ := 2 ^ a m j
def M (j : ℕ) : ℕ := 2 ^ ell m j
def Q (j : ℕ) : ℕ := 2 ^ b m j
def K (j : ℕ) : ℕ := 2 ^ kexp m j
def length (j : ℕ) : ℕ := ∑ i ∈ range j, ell m i
def Z (j : ℕ) : ℕ := 2 ^ length m j
def exSum (j : ℕ) : ℕ := ∑ i ∈ range j, ex m i
/-- Integer powers of two. -/
def tw (k : ℤ) : ℝ := (2 : ℝ) ^ k
def radius (j : ℕ) : ℝ := tw (-(ex m j : ℤ))
def delta (j : ℕ) : ℝ := tw (-(d m j : ℤ))
/-- The local scale `σ = R / 2^(n+4)` of both finite clouds. -/
def sigma (j : ℕ) : ℝ := tw (-((ex m j : ℤ) + m + 6))

/-! ### Natural-number facts -/

theorem P_ge : 64 ≤ P m := by
  unfold P
  have : 2 ^ 2 ≤ (m + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

theorem P_ge' : 16 * (m + 2) ^ 2 ≤ P m := le_rfl

theorem mu_succ (j : ℕ) : mu m (j + 1) = mu m j * P m ^ (2 * j + 1) := by
  unfold mu
  rw [← pow_add]
  congr 1
  ring

theorem mu_ge_P (j : ℕ) : P m ≤ mu m j := by
  unfold mu
  calc P m = P m ^ 1 := (pow_one _).symm
    _ ≤ P m ^ (j ^ 2 + 1) := Nat.pow_le_pow_right (by have := P_ge m; omega) (by omega)

theorem mu_pos (j : ℕ) : 0 < mu m j := by have := mu_ge_P m j; have := P_ge m; omega

theorem mu_mono : Monotone (mu m) := by
  apply monotone_nat_of_le_succ
  intro j
  unfold mu
  exact Nat.pow_le_pow_right (by have := P_ge m; omega)
    (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.le_succ j) 2) 1)

theorem mu_ge (j : ℕ) : 64 ≤ mu m j := (P_ge m).trans (mu_ge_P m j)

theorem mu_le_succ (j : ℕ) : P m * mu m j ≤ mu m (j + 1) := by
  rw [mu_succ]
  have h : P m ≤ P m ^ (2 * j + 1) := by
    calc P m = P m ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by have := P_ge m; omega) (by omega)
  nlinarith [mu_pos m j]

theorem mu_add (j : ℕ) : mu m (j + 1) = mu m j + e m j := by
  unfold e
  have := mu_le_succ m j
  have := P_ge m
  have : mu m j ≤ mu m (j + 1) := by nlinarith [mu_pos m j]
  omega

/-- The basic growth inequality `e_j ≥ 15 n² μ_j`. -/
theorem e_ge (j : ℕ) : 15 * (m + 2) ^ 2 * mu m j ≤ e m j := by
  have h1 := mu_le_succ m j
  have h2 := mu_add m j
  have h3 : mu m j ≤ (m + 2) ^ 2 * mu m j := by
    have : 1 ≤ (m + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith [mu_pos m j]
  unfold P at h1
  nlinarith

theorem ex_succ (j : ℕ) : ex m (j + 1) = ex m j + d m j := by
  unfold ex d
  rw [mu_add]
  ring

theorem a_spec (j : ℕ) : 2 * (m + 2) ^ 2 * mu m j ≤ (m + 3) * e m j := by
  have := e_ge m j
  nlinarith [mu_pos m j]

theorem b_spec (j : ℕ) : 2 * (m ^ 2 + 3 * m + 3) * mu m j ≤ (m + 1) * e m j + c0 m := by
  have := e_ge m j
  have h : 2 * (m ^ 2 + 3 * m + 3) ≤ 15 * (m + 2) ^ 2 := by nlinarith
  nlinarith [mu_pos m j]

theorem a_int (j : ℕ) :
    (a m j : ℤ) = (m + 3) * e m j - 2 * (m + 2) ^ 2 * mu m j := by
  unfold a
  rw [Nat.cast_sub (a_spec m j)]
  push_cast; ring

theorem b_int (j : ℕ) :
    (b m j : ℤ) = (m + 1) * e m j + c0 m - 2 * (m ^ 2 + 3 * m + 3) * mu m j := by
  unfold b
  rw [Nat.cast_sub (b_spec m j)]
  push_cast; ring

theorem d_ge (j : ℕ) : m + 8 + a m j ≤ d m j := by
  have ha := a_int m j
  have he := e_ge m j
  have hmu := mu_ge m j
  have hd : (d m j : ℤ) = 2 * (m + 2) * e m j := by unfold d; push_cast; ring
  have : ((m + 8 + a m j : ℕ) : ℤ) ≤ d m j := by
    push_cast
    rw [ha, hd]
    nlinarith
  exact_mod_cast this

theorem kexp_add (j : ℕ) : kexp m j + (m + 8) = d m j := by
  unfold kexp; have := d_ge m j; omega

/-- `2 ell + 2 n² ex = (n+1) d`: the identity `M δ^((n+1)/2) = R^(n²)`. -/
theorem ell_identity (j : ℕ) :
    2 * ell m j + 2 * (m + 2) ^ 2 * ex m j = (m + 3) * d m j := by
  have ha := a_int m j
  have h : ((2 * ell m j + 2 * (m + 2) ^ 2 * ex m j : ℕ) : ℤ) = ((m + 3) * d m j : ℕ) := by
    unfold ell ex d
    push_cast
    rw [ha]
    ring
  exact_mod_cast h

/-- `n b + d = ell + (n-1) ex + n c0`: the identity `Q^n R^n = 2^(n c0) M r_(j+1)`. -/
theorem b_identity (j : ℕ) :
    (m + 2) * b m j + d m j = ell m j + (m + 1) * ex m j + (m + 2) * c0 m := by
  have ha := a_int m j
  have hb := b_int m j
  have h : (((m + 2) * b m j + d m j : ℕ) : ℤ) =
      ((ell m j + (m + 1) * ex m j + (m + 2) * c0 m : ℕ) : ℤ) := by
    unfold ell ex d
    push_cast
    rw [ha, hb]
    ring
  exact_mod_cast h

theorem length_succ (j : ℕ) : length m (j + 1) = length m j + ell m j := by
  simp [length, sum_range_succ]

theorem exSum_succ (j : ℕ) : exSum m (j + 1) = exSum m j + ex m j := by
  simp [exSum, sum_range_succ]

theorem Z_succ (j : ℕ) : Z m (j + 1) = Z m j * M m j := by
  simp [Z, M, length_succ, pow_add]

/-- Telescoping: `2 length + 2 n² exSum + (n+1) ex_0 = (n+1) ex_j`. -/
theorem length_identity (j : ℕ) :
    2 * length m j + 2 * (m + 2) ^ 2 * exSum m j + (m + 3) * ex m 0 = (m + 3) * ex m j := by
  induction j with
  | zero => simp [length, exSum]
  | succ j ih =>
    rw [length_succ, exSum_succ, ex_succ]
    have := ell_identity m j
    nlinarith

theorem length_le (j : ℕ) : 2 * length m j ≤ (m + 3) * ex m j := by
  have := length_identity m j; omega

/-- The cover exponent: `length + b + a + μ ≤ ex_(j+1) + c0`. -/
theorem cover_exponent (j : ℕ) :
    length m j + b m j + a m j + mu m j ≤ ex m (j + 1) + c0 m := by
  have hl := length_le m j
  have ha := a_int m j
  have hb := b_int m j
  have hexs := ex_succ m j
  have he := e_ge m j
  have h : ((2 * (length m j + b m j + a m j + mu m j) : ℕ) : ℤ) ≤
      ((2 * (ex m (j + 1) + c0 m) : ℕ) : ℤ) := by
    have hl' : ((2 * length m j : ℕ) : ℤ) ≤ ((m + 3) * ex m j : ℕ) := by exact_mod_cast hl
    push_cast at hl' ⊢
    rw [hexs]
    unfold ex d at *
    push_cast at *
    rw [ha, hb]
    nlinarith [mu_pos m j]
  have h' : 2 * (length m j + b m j + a m j + mu m j) ≤ 2 * (ex m (j + 1) + c0 m) := by
    exact_mod_cast h
  omega

/-- `2 b + 4 ≤ ex + d`: rays on distinct lines are far apart. -/
theorem b_sep (j : ℕ) : 2 * b m j + 4 ≤ ex m j + d m j := by
  have hb := b_int m j
  have he := e_ge m j
  have hmu := mu_ge m j
  have h : ((2 * b m j + 4 : ℕ) : ℤ) ≤ ((ex m j + d m j : ℕ) : ℤ) := by
    unfold ex d
    push_cast
    rw [hb]
    unfold c0
    push_cast
    nlinarith
  exact_mod_cast h

/-- The Farey scale: `b ≥ 2 (ex + m + 5) + 10`. -/
theorem b_large (j : ℕ) : 2 * (ex m j + m + 5) + 10 ≤ b m j := by
  have hb := b_int m j
  have he := e_ge m j
  have hmu := mu_ge m j
  have h : ((2 * (ex m j + m + 5) + 10 : ℕ) : ℤ) ≤ (b m j : ℤ) := by
    unfold ex
    push_cast
    rw [hb]
    unfold c0
    push_cast
    nlinarith
  exact_mod_cast h

theorem b_ge_ex (j : ℕ) : ex m j ≤ b m j := by have := b_large m j; omega

theorem mu_ge_index (j : ℕ) : j ≤ mu m j := by
  have h1 : j < 2 ^ j := Nat.lt_two_pow_self
  have h2 : 2 ^ j ≤ P m ^ (j ^ 2 + 1) := by
    calc 2 ^ j ≤ P m ^ j := Nat.pow_le_pow_left (by have := P_ge m; omega) j
      _ ≤ P m ^ (j ^ 2 + 1) := Nat.pow_le_pow_right (by have := P_ge m; omega)
          (by nlinarith)
  unfold mu
  omega

theorem ex_ge_index (j : ℕ) : j ≤ ex m j := by
  have h1 : j < 2 ^ j := Nat.lt_two_pow_self
  have h2 : 2 ^ j ≤ P m ^ (j ^ 2 + 1) := by
    calc 2 ^ j ≤ P m ^ j := Nat.pow_le_pow_left (by have := P_ge m; omega) j
      _ ≤ P m ^ (j ^ 2 + 1) := Nat.pow_le_pow_right (by have := P_ge m; omega)
          (by nlinarith)
  unfold ex mu
  nlinarith

/-! ### Real numbers -/

theorem tw_add (a b : ℤ) : tw (a + b) = tw a * tw b := zpow_add₀ (by norm_num) a b
theorem tw_pos (a : ℤ) : 0 < tw a := zpow_pos (by norm_num) a
theorem tw_le {a b : ℤ} (h : a ≤ b) : tw a ≤ tw b := zpow_le_zpow_right₀ (by norm_num) h
theorem tw_zero : tw 0 = 1 := by simp [tw]
theorem tw_natCast (k : ℕ) : tw (k : ℤ) = (2 : ℝ) ^ k := by simp [tw]
theorem tw_nat (k : ℕ) : (((2 : ℕ) ^ k : ℕ) : ℝ) = tw (k : ℤ) := by rw [tw_natCast]; push_cast; rfl
theorem tw_two : tw 2 = 4 := by norm_num [tw]
theorem tw_four : tw 4 = 16 := by norm_num [tw]
theorem tw_neg_nat (k : ℕ) : tw (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
  simp [tw, zpow_neg, one_div, inv_pow]
theorem tw_pow (a : ℤ) (k : ℕ) : tw a ^ k = tw (k * a) := by
  unfold tw; rw [← zpow_natCast, ← zpow_mul, mul_comm]

theorem N_real (j : ℕ) : (N m j : ℝ) = tw (a m j) := tw_nat _
theorem M_real (j : ℕ) : (M m j : ℝ) = tw (ell m j) := tw_nat _
theorem Q_real (j : ℕ) : (Q m j : ℝ) = tw (b m j) := tw_nat _
theorem K_real (j : ℕ) : (K m j : ℝ) = tw (kexp m j) := tw_nat _
theorem Z_tw (j : ℕ) : (Z m j : ℝ) = tw (length m j) := tw_nat _

@[simp] theorem radius_pos (j : ℕ) : 0 < radius m j := tw_pos _
@[simp] theorem delta_pos (j : ℕ) : 0 < delta m j := tw_pos _
@[simp] theorem sigma_pos (j : ℕ) : 0 < sigma m j := tw_pos _

theorem radius_succ (j : ℕ) : radius m (j + 1) = radius m j * delta m j := by
  unfold radius delta; rw [← tw_add, ex_succ]; congr 1; push_cast; ring

theorem radius_le_one (j : ℕ) : radius m j ≤ 1 := by
  rw [← tw_zero]; exact tw_le (by omega)

theorem radius_half (j : ℕ) : radius m (j + 1) ≤ radius m j / 2 := by
  have h2 : radius m j / 2 = tw (-(ex m j : ℤ) - 1) := by
    unfold radius
    rw [sub_eq_add_neg, tw_add, show tw (-1) = 1 / 2 by norm_num [tw]]
    ring
  rw [h2]
  unfold radius
  apply tw_le
  have := ex_succ m j
  have := d_ge m j
  omega

theorem radius_antitone : Antitone (radius m) := by
  apply antitone_nat_of_succ_le
  intro j
  have := radius_half m j
  have := radius_pos m j
  linarith

theorem radius_tendsto_zero : Tendsto (radius m) atTop (𝓝 0) := by
  have h : Tendsto (ex m) atTop atTop := tendsto_atTop_mono (ex_ge_index m) tendsto_id
  have h2 : Tendsto (fun j => (1 / 2 : ℝ) ^ ex m j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp h
  exact h2.congr (fun j => by unfold radius; rw [tw_neg_nat])

theorem radius_zero_small : radius m 0 ≤ 1 / 1000 := by
  unfold radius
  rw [tw_neg_nat]
  have h : 10 ≤ ex m 0 := by unfold ex; have := mu_ge m 0; nlinarith
  calc (1 / 2 : ℝ) ^ ex m 0 ≤ (1 / 2) ^ 10 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    _ ≤ 1 / 1000 := by norm_num

theorem twelve_le_pow (m : ℕ) : 12 * (m + 2) ≤ 2 ^ (m + 6) := by
  have h := Nat.lt_two_pow_self (n := m + 2)
  have : 2 ^ (m + 6) = 16 * 2 ^ (m + 2) := by rw [show m + 6 = 4 + (m + 2) by ring, pow_add]; norm_num
  omega

/-- `12 (m+2) σ ≤ R`: the clouds stay in a quarter of the parent ball. -/
theorem sigma_mul_le (j : ℕ) : 12 * ((m : ℝ) + 2) * sigma m j ≤ radius m j := by
  have h : ((12 * (m + 2) : ℕ) : ℝ) ≤ ((2 ^ (m + 6) : ℕ) : ℝ) := by
    exact_mod_cast twelve_le_pow m
  rw [tw_nat] at h
  push_cast at h
  calc 12 * ((m : ℝ) + 2) * sigma m j ≤ tw ((m + 6 : ℕ) : ℤ) * sigma m j :=
        mul_le_mul_of_nonneg_right h (sigma_pos m j).le
    _ = radius m j := by
        unfold sigma radius; rw [← tw_add]; congr 1; push_cast; ring

theorem sigma_le_radius (j : ℕ) : sigma m j ≤ radius m j := by
  have := sigma_mul_le m j
  have := sigma_pos m j
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have : (1 : ℝ) ≤ 12 * ((m : ℝ) + 2) := by linarith
  nlinarith

/-- `4 r_(j+1) K = σ`: the radial progression spans exactly the local scale. -/
theorem radial_span (j : ℕ) : 4 * radius m (j + 1) * K m j = sigma m j := by
  rw [K_real, ← tw_two]
  unfold radius sigma
  rw [← tw_add, ← tw_add]
  congr 1
  have := kexp_add m j
  have := ex_succ m j
  omega

/-- The grid spacing `σ/N` exceeds `4 r_(j+1)`. -/
theorem grid_spacing (j : ℕ) : 4 * radius m (j + 1) ≤ sigma m j / N m j := by
  rw [N_real, ← tw_two, div_eq_mul_inv, show (tw (a m j))⁻¹ = tw (-(a m j : ℤ)) by
    unfold tw; rw [zpow_neg]]
  unfold radius sigma
  rw [← tw_add, ← tw_add]
  apply tw_le
  have := d_ge m j
  have := ex_succ m j
  omega

/-- `16 r_(j+1) Q² ≤ 1`, so lines with slopes `1/Q²` apart are `4 r_(j+1)` apart. -/
theorem ray_spacing (j : ℕ) : 16 * radius m (j + 1) * (Q m j : ℝ) ^ 2 ≤ 1 := by
  rw [Q_real, tw_pow, ← tw_four, ← tw_zero]
  unfold radius
  rw [← tw_add, ← tw_add]
  apply tw_le
  have := b_sep m j
  have := ex_succ m j
  push_cast
  omega

theorem Q_ge_one (j : ℕ) : 1 ≤ Q m j := Nat.one_le_two_pow

theorem Q_pos (j : ℕ) : 0 < Q m j := Nat.two_pow_pos _

theorem eight_dvd_Q (j : ℕ) : 8 ∣ Q m j := by
  unfold Q
  have h3 : 3 ≤ b m j := by have := b_large m j; omega
  have h : (2 : ℕ) ^ 3 ∣ 2 ^ b m j := Nat.pow_dvd_pow 2 h3
  simpa using h

theorem N_pos (j : ℕ) : 0 < N m j := Nat.two_pow_pos _
theorem M_pos (j : ℕ) : 0 < M m j := Nat.two_pow_pos _
theorem Z_pos (j : ℕ) : 0 < Z m j := Nat.two_pow_pos _
theorem M_eq (j : ℕ) : M m j = N m j ^ (m + 2) := by
  unfold M N ell; rw [← pow_mul, Nat.mul_comm]

/-- The window width `2σ` is small. -/
theorem two_sigma_le (j : ℕ) : 2 * sigma m j ≤ 1 := by
  rw [show (2 : ℝ) = tw 1 by norm_num [tw], ← tw_zero]
  unfold sigma
  rw [← tw_add]
  apply tw_le
  omega

/-- The width-`2σ` window times `Q` is `2^(b - ex - m - 5)`. -/
theorem uQ_eq (j : ℕ) :
    2 * sigma m j * Q m j = (2 : ℝ) ^ (b m j - (ex m j + m + 5)) := by
  rw [Q_real, ← tw_natCast, show (2 : ℝ) = tw 1 by norm_num [tw]]
  unfold sigma
  rw [← tw_add, ← tw_add]
  congr 1
  have := b_large m j
  omega

theorem linear_le_two_pow (t : ℕ) (ht : 10 ≤ t) : 48 * t + 24 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih => rw [pow_succ]; omega

/-- The Farey hypothesis `24 (1 + log Q) ≤ 2σ Q`. -/
theorem farey_admissible (j : ℕ) :
    24 * (1 + Real.log (Q m j)) ≤ 2 * sigma m j * Q m j := by
  rw [uQ_eq]
  set t := b m j - (ex m j + m + 5) with ht
  have hb := b_large m j
  have hbt : b m j ≤ 2 * t := by omega
  have ht10 : 10 ≤ t := by omega
  have hlog : Real.log (Q m j) ≤ b m j := by
    unfold Q
    push_cast
    rw [Real.log_pow]
    have : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hb0 : (0 : ℝ) ≤ b m j := by positivity
    nlinarith
  have hpow : ((48 * t + 24 : ℕ) : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) := by
    exact_mod_cast linear_le_two_pow t ht10
  have hbt' : (b m j : ℝ) ≤ 2 * t := by exact_mod_cast hbt
  push_cast at hpow
  linarith

/-- Ray count: `(2K+1) · (2σ) Q²/32 · (2σ Q/16)^m ≥ M`. -/
theorem ray_count (j : ℕ) :
    (M m j : ℝ) ≤ (2 * K m j + 1 : ℝ) *
      (2 * sigma m j * (Q m j : ℝ) ^ 2 / 32 * (2 * sigma m j * Q m j / 16) ^ m) := by
  have hK : (2 * K m j : ℝ) ≤ 2 * K m j + 1 := by linarith
  have hpos : 0 ≤ 2 * sigma m j * (Q m j : ℝ) ^ 2 / 32 * (2 * sigma m j * Q m j / 16) ^ m := by
    have := sigma_pos m j
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hK hpos)
  have h2 : (2 : ℝ) = tw 1 := by norm_num [tw]
  have h32 : (1 / 32 : ℝ) = tw (-5) := by norm_num [tw]
  have h16 : (1 / 16 : ℝ) = tw (-4) := by norm_num [tw]
  have e1 : 2 * sigma m j * (Q m j : ℝ) ^ 2 / 32 =
      tw (1 - ((ex m j : ℤ) + m + 6) + 2 * b m j - 5) := by
    rw [Q_real, tw_pow, div_eq_mul_one_div _ (32 : ℝ), h32, h2]
    unfold sigma
    simp only [← tw_add]
    congr 1
  have e2 : 2 * sigma m j * (Q m j : ℝ) / 16 =
      tw (1 - ((ex m j : ℤ) + m + 6) + b m j - 4) := by
    rw [Q_real, div_eq_mul_one_div _ (16 : ℝ), h16, h2]
    unfold sigma
    simp only [← tw_add]
    congr 1
    try ring
  have hrhs : (2 * K m j : ℝ) *
      (2 * sigma m j * (Q m j : ℝ) ^ 2 / 32 * (2 * sigma m j * Q m j / 16) ^ m) =
      tw (1 + kexp m j + (1 - ((ex m j : ℤ) + m + 6) + 2 * b m j - 5) +
        m * (1 - ((ex m j : ℤ) + m + 6) + b m j - 4)) := by
    rw [e1, e2, tw_pow, K_real, h2]
    simp only [← tw_add]
    congr 1
    ring
  rw [hrhs, M_real]
  apply tw_le
  have hbI := b_identity m j
  have hk := kexp_add m j
  have hbI' : ((m : ℤ) + 2) * b m j + d m j = ell m j + ((m : ℤ) + 1) * ex m j + ((m : ℤ) + 2) * c0 m := by
    exact_mod_cast hbI
  have hk' : (kexp m j : ℤ) + (m + 8) = d m j := by exact_mod_cast hk
  unfold c0 at hbI'
  push_cast at hbI'
  nlinarith

/-- `Q^n R^n = 2^(n c0) M r_(j+1)`. -/
theorem area_identity (j : ℕ) :
    (Q m j : ℝ) ^ (m + 2) * radius m j ^ (m + 2) =
      2 ^ ((m + 2) * c0 m) * M m j * radius m (j + 1) := by
  unfold radius
  rw [Q_real, M_real, ← tw_natCast, tw_pow, tw_pow]
  simp only [← tw_add]
  congr 1
  have hbI : ((m : ℤ) + 2) * b m j + d m j = ell m j + ((m : ℤ) + 1) * ex m j + ((m : ℤ) + 2) * c0 m := by
    exact_mod_cast b_identity m j
  have hex : (ex m (j + 1) : ℤ) = ex m j + d m j := by exact_mod_cast ex_succ m j
  push_cast
  rw [hex]
  linarith

theorem RQ_ge_one (j : ℕ) : 1 ≤ radius m j * Q m j := by
  rw [Q_real, ← tw_zero]
  unfold radius
  rw [← tw_add]
  apply tw_le
  have := b_ge_ex m j
  omega

theorem Q_sq_radius_le (j : ℕ) : (Q m j : ℝ) ^ 2 * radius m (j + 1) ≤ 1 := by
  have := ray_spacing m j
  have := radius_pos m (j + 1)
  nlinarith [sq_nonneg (Q m j : ℝ)]

/-- The total cover budget of one designated transition. -/
theorem cover_budget (j : ℕ) :
    (Z m j : ℝ) * Q m j * N m j * radius m (j + 1) ≤ tw ((c0 m : ℤ) - mu m j) := by
  rw [Z_tw, Q_real, N_real]
  unfold radius
  simp only [← tw_add]
  apply tw_le
  have := cover_exponent m j
  omega

theorem cover_budget_tendsto :
    Tendsto (fun j => tw ((c0 m : ℤ) - mu m j)) atTop (𝓝 0) := by
  have h : Tendsto (mu m) atTop atTop := tendsto_atTop_mono (mu_ge_index m) tendsto_id
  have h2 : Tendsto (fun j => (2 : ℝ) ^ c0 m * (1 / 2 : ℝ) ^ mu m j) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).comp h)
  refine h2.congr (fun j => ?_)
  rw [sub_eq_add_neg, tw_add, tw_natCast, tw_neg_nat]

/-! ### Frostman exponents -/

/-- The critical dimension `s = (n+1)/2`. -/
def s : ℝ := ((m : ℝ) + 3) / 2

/-- The real exponent of `Z_j r_j^t`. -/
theorem Z_radius_rpow (j : ℕ) (t : ℝ) :
    (Z m j : ℝ) * radius m j ^ t = 2 ^ ((length m j : ℝ) - t * ex m j) := by
  have hr : radius m j = (2 : ℝ) ^ (-(ex m j : ℝ)) := by
    unfold radius tw
    rw [← Real.rpow_intCast]
    push_cast
    ring_nf
  have hZ : (Z m j : ℝ) = (2 : ℝ) ^ (length m j : ℝ) := by
    rw [Real.rpow_natCast]; unfold Z; push_cast; ring
  rw [hr, hZ, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  congr 1
  ring

theorem length_real (j : ℕ) :
    (length m j : ℝ) = s m * ex m j - (m + 2) ^ 2 * exSum m j - s m * ex m 0 := by
  have h := length_identity m j
  have h' : ((2 * length m j + 2 * (m + 2) ^ 2 * exSum m j + (m + 3) * ex m 0 : ℕ) : ℝ) =
      ((m + 3) * ex m j : ℕ) := by exact_mod_cast h
  push_cast at h'
  unfold s
  linarith

theorem mu_sum_le (j : ℕ) : ∑ i ∈ range (j + 1), mu m i ≤ 2 * mu m j := by
  induction j with
  | zero => simp only [zero_add, Finset.sum_range_one]; omega
  | succ j ih =>
    rw [sum_range_succ]
    have := mu_le_succ m j
    have := P_ge m
    nlinarith [mu_pos m j]

theorem exSum_le (j : ℕ) : exSum m (j + 1) ≤ 2 * ex m j := by
  have h := mu_sum_le m j
  have : exSum m (j + 1) = 2 * (m + 2) * ∑ i ∈ range (j + 1), mu m i := by
    unfold exSum ex; rw [mul_sum]
  rw [this]
  calc 2 * (m + 2) * ∑ i ∈ range (j + 1), mu m i ≤ 2 * (m + 2) * (2 * mu m j) :=
        Nat.mul_le_mul_left _ h
    _ = 2 * ex m j := by unfold ex; ring

/-- For every exponent below `s`, the cylinder masses dominate a fixed power. -/
theorem frostman_tendsto {t : ℝ} (ht : t < s m) :
    Tendsto (fun j => (length m j : ℝ) - t * ex m j) atTop atTop := by
  have hε : 0 < s m - t := by linarith
  set C : ℝ := 2 * (m + 2) ^ 2 + s m with hC
  have hs0 : 0 ≤ s m := by unfold s; positivity
  have hshift : Tendsto (fun j => (length m (j + 1) : ℝ) - t * ex m (j + 1)) atTop atTop := by
    -- lower bound: (s - t) ex_(j+1) - C ex_j
    have hlow : ∀ j, (s m - t) * ex m (j + 1) - C * ex m j ≤
        (length m (j + 1) : ℝ) - t * ex m (j + 1) := by
      intro j
      rw [length_real]
      have hsum : (exSum m (j + 1) : ℝ) ≤ 2 * ex m j := by exact_mod_cast exSum_le m j
      have hex0 : (ex m 0 : ℝ) ≤ ex m j := by
        have : ex m 0 ≤ ex m j := by
          unfold ex
          have : mu m 0 ≤ mu m j := mu_mono m (Nat.zero_le j)
          exact Nat.mul_le_mul_left _ this
        exact_mod_cast this
      have hm : (0 : ℝ) ≤ (m + 2) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsum hm, mul_le_mul_of_nonneg_left hex0 hs0]
    apply tendsto_atTop_mono hlow
    -- (s - t) ex_(j+1) - C ex_j ≥ ex_j ((s - t) P - C) for P ≥ ... and ex_j → ∞
    have hP : Tendsto (fun j => ((s m - t) * P m ^ (2 * j + 1) - C) * ex m j) atTop atTop := by
      have hex : Tendsto (fun j => (ex m j : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (ex_ge_index m) tendsto_id)
      have hPj : Tendsto (fun j : ℕ => (s m - t) * (P m : ℝ) ^ (2 * j + 1) - C) atTop atTop := by
        have hP1 : (1 : ℝ) < P m := by have := P_ge m; exact_mod_cast (by omega : 1 < P m)
        have h1 : Tendsto (fun j : ℕ => (P m : ℝ) ^ (2 * j + 1)) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt hP1).comp
            (tendsto_atTop_mono (fun j => show j ≤ 2 * j + 1 by omega) tendsto_id)
        exact tendsto_atTop_add_const_right _ (-C) (h1.const_mul_atTop hε) |>.congr
          (fun j => by ring)
      exact hPj.atTop_mul_atTop₀ hex
    apply hP.congr'
    filter_upwards with j
    have hex : (ex m (j + 1) : ℝ) = P m ^ (2 * j + 1) * ex m j := by
      unfold ex; rw [mu_succ]; push_cast; ring
    rw [hex]; ring
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

theorem frostman_constant {t : ℝ} (ht : t < s m) :
    ∃ c : ℝ, 0 < c ∧ ∀ j, c ≤ (Z m j : ℝ) * radius m j ^ t := by
  have h := frostman_tendsto m ht
  have h2 : Tendsto (fun j => (2 : ℝ) ^ ((length m j : ℝ) - t * ex m j)) cofinite atTop := by
    rw [Nat.cofinite_eq_atTop]
    exact (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp h
  obtain ⟨j₀, hj₀⟩ := h2.exists_forall_le
  refine ⟨2 ^ ((length m j₀ : ℝ) - t * ex m j₀), by positivity, fun j => ?_⟩
  rw [Z_radius_rpow]
  exact hj₀ j

/-- The endpoint covering cost tends to zero. -/
theorem endpoint_cost_tendsto :
    Tendsto (fun j => (Z m j : ℝ) * (2 * radius m j) ^ s m) atTop (𝓝 0) := by
  have hs0 : 0 ≤ s m := by unfold s; positivity
  have heq : ∀ j, (Z m j : ℝ) * (2 * radius m j) ^ s m =
      2 ^ s m * 2 ^ ((length m j : ℝ) - s m * ex m j) := by
    intro j
    rw [Real.mul_rpow (by norm_num) (radius_pos m j).le, ← Z_radius_rpow]
    ring
  simp_rw [heq]
  have hexp : Tendsto (fun j => (length m j : ℝ) - s m * ex m j) atTop atBot := by
    have hle : ∀ j, (length m j : ℝ) - s m * ex m j ≤ -((m + 2 : ℝ) ^ 2 * exSum m j) := by
      intro j
      rw [length_real]
      have : 0 ≤ s m * ex m 0 := by positivity
      linarith
    apply tendsto_atBot_mono hle
    apply tendsto_neg_atTop_atBot.comp
    have hsum : Tendsto (fun j => (exSum m j : ℝ)) atTop atTop := by
      apply tendsto_natCast_atTop_atTop.comp
      have h1 : Tendsto (fun j => exSum m (j + 1)) atTop atTop :=
        tendsto_atTop_mono (fun j => show j ≤ exSum m (j + 1) by
          rw [exSum_succ]; have := ex_ge_index m j; omega) tendsto_id
      exact (tendsto_add_atTop_iff_nat 1).mp h1
    exact hsum.const_mul_atTop (by positivity)
  have := (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp hexp
  simpa using this.const_mul (2 ^ s m)

end DotProductSet.Scales
