import DotProductSet.Schedule
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn
import Mathlib.Tactic

/-!
# Ball trees in an arbitrary metric space

The nested-ball construction, the binary address space, the push-forward of the
fair coin product measure and the cylinder masses, for an arbitrary proper metric
space.
The address bookkeeping `addressLength` and the designated-ball rule
`designatedKind` follow.
-/

set_option linter.unusedSectionVars false

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace DotProductSet

/-- The finite geometric input to the nested construction. It contains only
centres and radii; no limiting set or measure is assumed. -/
structure BallTree (X : Type*) [MetricSpace X] where
  length : ℕ → ℕ
  length_mono : Monotone length
  length_unbounded : ∀ k : ℕ, ∃ j, k < length j
  radius : ℕ → ℝ
  radius_nonneg : ∀ j, 0 ≤ radius j
  radius_zero : Tendsto radius atTop (𝓝 0)
  center : (j : ℕ) → (Fin (length j) → Bool) → X
  center_nested : ∀ (j : ℕ) (b : ℕ → Bool),
    dist (center (j + 1) (fun i => b i)) (center j (fun i => b i)) +
      radius (j + 1) ≤ radius j
  level_disjoint : ∀ j, Pairwise fun u v : Fin (length j) → Bool =>
    Disjoint (closedBall (center j u) (radius j))
      (closedBall (center j v) (radius j))

namespace BallTree

variable {X : Type*} [MetricSpace X] [ProperSpace X] (T : BallTree X)

abbrev Word (j : ℕ) := Fin (T.length j) → Bool

def wordPrefix (b : ℕ → Bool) (j : ℕ) : T.Word j := fun i => b i

def ball (j : ℕ) (u : T.Word j) : Set X :=
  closedBall (T.center j u) (T.radius j)

def branch (b : ℕ → Bool) (j : ℕ) : Set X := T.ball j (T.wordPrefix b j)

theorem branch_nested (b : ℕ → Bool) (j : ℕ) :
    T.branch b (j + 1) ⊆ T.branch b j := by
  intro x hx
  have hx' : dist x (T.center (j + 1) (T.wordPrefix b (j + 1))) ≤ T.radius (j + 1) := hx
  have h := T.center_nested j b
  change dist x (T.center j (T.wordPrefix b j)) ≤ T.radius j
  have ht := dist_triangle x (T.center (j + 1) (T.wordPrefix b (j + 1)))
    (T.center j (T.wordPrefix b j))
  change dist (T.center (j + 1) (T.wordPrefix b (j + 1)))
    (T.center j (T.wordPrefix b j)) + T.radius (j + 1) ≤ T.radius j at h
  linarith

theorem branch_nonempty (b : ℕ → Bool) : (⋂ j, T.branch b j).Nonempty := by
  apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (T.branch b) (T.branch_nested b)
  · intro j
    exact ⟨T.center j (T.wordPrefix b j), by simp [branch, ball, T.radius_nonneg]⟩
  · exact isCompact_closedBall _ _
  · intro j
    exact isClosed_closedBall

/-- A point is obtained by Cantor's intersection theorem on each binary branch. -/
noncomputable def realize (b : ℕ → Bool) : X := (T.branch_nonempty b).some

theorem realize_mem (b : ℕ → Bool) (j : ℕ) :
    T.realize b ∈ T.ball j (T.wordPrefix b j) := by
  exact mem_iInter.mp (T.branch_nonempty b).some_mem j

theorem realize_dist_center (b : ℕ → Bool) (j : ℕ) :
    dist (T.realize b) (T.center j (T.wordPrefix b j)) ≤ T.radius j :=
  T.realize_mem b j

theorem same_ball_dist (j : ℕ) (u : T.Word j) {x y : X}
    (hx : x ∈ T.ball j u) (hy : y ∈ T.ball j u) : dist x y ≤ 2 * T.radius j := by
  have hx' : dist x (T.center j u) ≤ T.radius j := hx
  have hy' : dist y (T.center j u) ≤ T.radius j := hy
  calc
    dist x y ≤ dist x (T.center j u) + dist (T.center j u) y := dist_triangle _ _ _
    _ ≤ 2 * T.radius j := by rw [dist_comm (T.center j u) y]; linarith

theorem branch_unique (b : ℕ → Bool) {x y : X}
    (hx : ∀ j, x ∈ T.branch b j) (hy : ∀ j, y ∈ T.branch b j) : x = y := by
  have hzero : Tendsto (fun j => 2 * T.radius j) atTop (𝓝 (0 : ℝ)) := by
    simpa using tendsto_const_nhds.mul T.radius_zero
  have hle : dist x y ≤ 0 := ge_of_tendsto hzero
    (Eventually.of_forall fun j => T.same_ball_dist j _ (hx j) (hy j))
  exact dist_le_zero.mp hle

theorem realize_injective : Function.Injective T.realize := by
  intro b c hbc
  have hp : ∀ j, T.wordPrefix b j = T.wordPrefix c j := by
    intro j
    by_contra h
    have hd := T.level_disjoint j h
    have hb := T.realize_mem b j
    have hc := T.realize_mem c j
    rw [← hbc] at hc
    exact Set.disjoint_left.mp hd hb hc
  funext k
  obtain ⟨j, hj⟩ := T.length_unbounded k
  exact congrFun (hp j) ⟨k, hj⟩

theorem realize_continuous : Continuous T.realize := by
  rw [Metric.continuous_iff']
  intro b ε hε
  have hz : Tendsto (fun j => 2 * T.radius j) atTop (𝓝 (0 : ℝ)) := by
    simpa using tendsto_const_nhds.mul T.radius_zero
  have he := hz.eventually (gt_mem_nhds hε)
  obtain ⟨j, hj⟩ := eventually_atTop.mp he
  rw [_root_.eventually_nhds_iff]
  refine ⟨PiNat.cylinder b (T.length j), ?_, PiNat.isOpen_cylinder (fun _ : ℕ => Bool) b (T.length j),
    PiNat.self_mem_cylinder _ _⟩
  intro c hc
  have hp : T.wordPrefix c j = T.wordPrefix b j := by
    funext i
    exact hc i i.isLt
  exact (T.same_ball_dist j (T.wordPrefix b j)
    (by simpa [hp] using T.realize_mem c j) (T.realize_mem b j)).trans_lt (hj j le_rfl)

/-- The limiting set is constructed as the compact image of binary address space. -/
def limitSet : Set X := Set.range T.realize

theorem limitSet_nonempty : T.limitSet.Nonempty := ⟨T.realize (fun _ => false), ⟨_, rfl⟩⟩

theorem limitSet_compact : IsCompact T.limitSet := by
  exact isCompact_range T.realize_continuous

theorem cover (j : ℕ) : T.limitSet ⊆ ⋃ u : T.Word j, T.ball j u := by
  rintro x ⟨b, rfl⟩
  exact mem_iUnion.mpr ⟨T.wordPrefix b j, T.realize_mem b j⟩

def extend (j : ℕ) (u : T.Word j) : ℕ → Bool :=
  fun k => if h : k < T.length j then u ⟨k, h⟩ else false

@[simp] theorem wordPrefix_extend (j : ℕ) (u : T.Word j) :
    T.wordPrefix (T.extend j u) j = u := by
  funext i
  simp [wordPrefix, extend, i.isLt]

theorem word_card (j : ℕ) : Fintype.card (T.Word j) = 2 ^ T.length j := by
  simp [Word]

/-- The inverse address map exists on the actually constructed set. -/
noncomputable def code (x : T.limitSet) : ℕ → Bool :=
  Classical.choose x.property

theorem realize_code (x : T.limitSet) : T.realize (T.code x) = x :=
  Classical.choose_spec x.property

theorem code_injective : Function.Injective T.code := by
  intro x y h
  apply Subtype.ext
  rw [← T.realize_code x, ← T.realize_code y, h]

theorem code_realize (b : ℕ → Bool) :
    T.code ⟨T.realize b, ⟨b, rfl⟩⟩ = b := by
  apply T.realize_injective
  exact T.realize_code _

/-- Addresses on the ambient space, extended arbitrarily outside the limit set. -/
noncomputable def ambientCode (x : X) : ℕ → Bool := by
  classical
  exact if hx : x ∈ T.limitSet then T.code ⟨x, hx⟩ else fun _ => false

theorem ambientCode_of_mem {x : X} (hx : x ∈ T.limitSet) :
    T.ambientCode x = T.code ⟨x, hx⟩ := by
  simp [ambientCode, hx]

theorem ambientCode_realize (b : ℕ → Bool) : T.ambientCode (T.realize b) = b := by
  rw [T.ambientCode_of_mem (show T.realize b ∈ T.limitSet from ⟨b, rfl⟩)]
  exact T.code_realize b

theorem realize_ambientCode {x : X} (hx : x ∈ T.limitSet) :
    T.realize (T.ambientCode x) = x := by
  rw [T.ambientCode_of_mem hx]
  exact T.realize_code ⟨x, hx⟩

theorem ambientCode_mem {x : X} (hx : x ∈ T.limitSet) (j : ℕ) :
    x ∈ T.ball j (T.wordPrefix (T.ambientCode x) j) := by
  rw [T.ambientCode_of_mem hx]
  have h := T.realize_mem (T.code ⟨x, hx⟩) j
  simpa [T.realize_code ⟨x, hx⟩] using h

theorem ambientCode_dist_center {x : X} (hx : x ∈ T.limitSet) (j : ℕ) :
    dist x (T.center j (T.wordPrefix (T.ambientCode x) j)) ≤ T.radius j :=
  T.ambientCode_mem hx j

theorem ambientCode_injOn : Set.InjOn T.ambientCode T.limitSet := by
  intro x hx y hy hxy
  rw [← T.realize_ambientCode hx, ← T.realize_ambientCode hy, hxy]

/-- The fair coin measure is the true uniform probability on the two-point space. -/
noncomputable def coin : Measure Bool := ProbabilityTheory.uniformOn Set.univ

instance coin_probability : IsProbabilityMeasure coin := by
  unfold coin
  infer_instance

theorem coin_singleton (b : Bool) : coin {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [coin, ProbabilityTheory.uniformOn_univ]
  simp [ENNReal.div_eq_inv_mul]

/-- Countably many independent fair coins, rather than an assumed cylinder mass. -/
noncomputable def addressMeasure : Measure (ℕ → Bool) := Measure.infinitePi (fun _ => coin)

instance addressMeasure_probability : IsProbabilityMeasure addressMeasure := by
  unfold addressMeasure
  infer_instance

theorem cylinder_mass (b : ℕ → Bool) (n : ℕ) :
    addressMeasure (PiNat.cylinder b n) = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  rw [PiNat.cylinder_eq_pi, addressMeasure,
    Measure.infinitePi_pi _ (by intro i hi; exact measurableSet_singleton _)]
  simp [coin_singleton, ← ENNReal.inv_pow]

section MeasureSection
variable [MeasurableSpace X] [BorelSpace X]

/-- The measure on the space is the push-forward of the uniform product probability. -/
noncomputable def measure : Measure X := Measure.map T.realize addressMeasure

instance measure_probability : IsProbabilityMeasure T.measure := by
  unfold measure
  infer_instance

theorem measure_limitSet : T.measure T.limitSet = 1 := by
  rw [measure, Measure.map_apply T.realize_continuous.measurable
    T.limitSet_compact.measurableSet]
  have h : T.realize ⁻¹' T.limitSet = Set.univ := by
    ext b
    simp [limitSet]
  rw [h]
  exact measure_univ

theorem measure_compl_limitSet : T.measure T.limitSetᶜ = 0 := by
  rw [measure, Measure.map_apply T.realize_continuous.measurable
    T.limitSet_compact.isClosed.isOpen_compl.measurableSet]
  have h : T.realize ⁻¹' T.limitSetᶜ = ∅ := by
    ext b
    simp [limitSet]
  simp [h]

/-- Every level ball has exactly the uniform cylinder mass. -/
theorem ball_mass (j : ℕ) (b : ℕ → Bool) :
    T.measure (T.ball j (T.wordPrefix b j)) = ((2 : ℝ≥0∞) ^ T.length j)⁻¹ := by
  have hms : MeasurableSet (T.ball j (T.wordPrefix b j)) := isClosed_closedBall.measurableSet
  rw [measure, Measure.map_apply T.realize_continuous.measurable hms]
  have hp : T.realize ⁻¹' T.ball j (T.wordPrefix b j) = PiNat.cylinder b (T.length j) := by
    ext c
    constructor
    · intro hc
      have hcb : T.wordPrefix c j = T.wordPrefix b j := by
        by_contra h
        exact Set.disjoint_left.mp (T.level_disjoint j h) (T.realize_mem c j) hc
      intro i hi
      exact congrFun hcb ⟨i, hi⟩
    · intro hc
      have hcb : T.wordPrefix c j = T.wordPrefix b j := funext fun i => hc i i.isLt
      simpa [hcb] using T.realize_mem c j
  rw [hp]
  exact cylinder_mass b _

theorem ball_mass_all (j : ℕ) (u : T.Word j) :
    T.measure (T.ball j u) = ((2 : ℝ≥0∞) ^ T.length j)⁻¹ := by
  simpa using T.ball_mass j (T.extend j u)

end MeasureSection

theorem code_mem (x : T.limitSet) (j : ℕ) :
    x.1 ∈ T.ball j (T.wordPrefix (T.code x) j) := by
  simpa [T.realize_code x] using T.realize_mem (T.code x) j

/-- Four-radius centre separation proves the disjointness used in the tree. -/
theorem disjoint_balls_of_separated {c d : X} {r : ℝ}
    (hr : 0 < r) (hcd : 4 * r ≤ dist c d) :
    Disjoint (closedBall c r) (closedBall d r) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hx' : dist x c ≤ r := hx
  have hy' : dist x d ≤ r := hy
  have ht := dist_triangle c x d
  rw [dist_comm c x] at ht
  linarith


end BallTree

/-- Number of binary digits written after `j` transitions. -/
def addressLength (ell : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, ell i

@[simp] theorem addressLength_zero (ell : ℕ → ℕ) : addressLength ell 0 = 0 := by
  simp [addressLength]

@[simp] theorem addressLength_succ (ell : ℕ → ℕ) (j : ℕ) :
    addressLength ell (j + 1) = addressLength ell j + ell j := by
  simp [addressLength, Finset.sum_range_succ]

theorem addressLength_mono (ell : ℕ → ℕ) : Monotone (addressLength ell) := by
  apply monotone_nat_of_le_succ
  intro j
  simp

theorem le_addressLength (ell : ℕ → ℕ) (hell : ∀ j, 1 ≤ ell j) (j : ℕ) :
    j ≤ addressLength ell j := by
  induction j with
  | zero => simp
  | succ j ih => rw [addressLength_succ]; have := hell j; omega

/-- The designated-ball choice: `true` (a ray parent) exactly when the parent's
label begins with the designated label of level `Schedule.level j`, that is, when
the parent lies inside the designated ball. Since `Schedule.level j ≤ j`, the
designated ball has already been constructed. -/
def designatedKind (ell : ℕ → ℕ) (j : ℕ) (u : Fin (addressLength ell j) → Bool) : Bool :=
  decide (∀ i : Fin (addressLength ell j), i.val < addressLength ell (Schedule.level j) →
    u i = (Schedule.tag j).testBit i.val)

/-- For a pin with address `b` and any level `ℓ`, at arbitrarily late transitions the
pin's parent is a ray parent, while every parent whose label differs from `b` within
the first `addressLength ell ℓ` digits (every point outside the pin's level-`ℓ`
ball) is a grid parent. One choice serves the whole target set at once. -/
theorem designatedKind_uniform (ell : ℕ → ℕ) (b : ℕ → Bool) (ℓ J : ℕ) :
    ∃ j : ℕ, J ≤ j ∧
      designatedKind ell j (fun i => b i) = true ∧
      ∀ c : ℕ → Bool, (∃ i < addressLength ell ℓ, c i ≠ b i) →
        designatedKind ell j (fun i => c i) = false := by
  obtain ⟨m, -, hm⟩ := Schedule.exists_tag b (addressLength ell ℓ)
  obtain ⟨j, hJ, hl, ht⟩ := Schedule.recurrent ℓ m J
  have hle : addressLength ell ℓ ≤ addressLength ell j := by
    rw [← hl]
    exact addressLength_mono ell (Schedule.level_le j)
  refine ⟨j, hJ, ?_, ?_⟩
  · apply decide_eq_true
    intro i hi
    rw [hl] at hi
    rw [ht]
    exact (hm i hi).symm
  · rintro c ⟨i, hi, hci⟩
    apply decide_eq_false
    intro h
    have hc := h ⟨i, lt_of_lt_of_le hi hle⟩ (by rw [hl]; exact hi)
    rw [ht] at hc
    exact hci (hc.trans (hm i hi))

/-- A child-cloud recipe, defined at every geometrically admissible parent.
The only existence assumptions are finite clouds with the proved local
containment and separation properties. Neither a limit set nor a measure
occurs among these inputs. -/
structure CloudRecipe (X : Type*) [MetricSpace X] where
  ell : ℕ → ℕ
  ell_pos : ∀ j, 1 ≤ ell j
  radius : ℕ → ℝ
  radius_pos : ∀ j, 0 < radius j
  radius_half : ∀ j, radius (j + 1) ≤ radius j / 2
  radius_zero : Tendsto radius atTop (𝓝 0)
  origin : X
  kind : (j : ℕ) → (Fin (addressLength ell j) → Bool) → Bool
  child : (j : ℕ) → (c : X) →
    (closedBall c (radius j) ⊆ closedBall origin (radius 0)) →
    Bool → (Fin (ell j) → Bool) → X
  child_close : ∀ j c hc a u, dist (child j c hc a u) c ≤ radius j / 4
  child_separated : ∀ j c hc a u v, u ≠ v →
    4 * radius (j + 1) ≤ dist (child j c hc a u) (child j c hc a v)

namespace CloudRecipe

variable {X : Type*} [MetricSpace X] [ProperSpace X] (C : CloudRecipe X)

abbrev Word (j : ℕ) := Fin (addressLength C.ell j) → Bool

/-- The parent label and the new binary block are literal restrictions of the child label. -/
def parent (j : ℕ) (u : C.Word (j + 1)) : C.Word j :=
  fun i => u ⟨i, by have := i.isLt; rw [addressLength_succ]; omega⟩

def block (j : ℕ) (u : C.Word (j + 1)) : Fin (C.ell j) → Bool :=
  fun i => u ⟨addressLength C.ell j + i, by rw [addressLength_succ]; omega⟩

theorem split_injective (j : ℕ) {u v : C.Word (j + 1)}
    (hp : C.parent j u = C.parent j v) (hb : C.block j u = C.block j v) : u = v := by
  funext i
  by_cases hi : i.val < addressLength C.ell j
  · exact congrFun hp ⟨i, hi⟩
  · have he : i.val - addressLength C.ell j < C.ell j := by
      have hiLt := i.isLt
      have hs := addressLength_succ C.ell j
      omega
    have h := congrFun hb ⟨i.val - addressLength C.ell j, he⟩
    simpa [block, show addressLength C.ell j + (i.val - addressLength C.ell j) = i.val by omega] using h

theorem child_ball_subset (j : ℕ) (c : X)
    (hc : closedBall c (C.radius j) ⊆ closedBall C.origin (C.radius 0))
    (a : Bool) (u : Fin (C.ell j) → Bool) :
    closedBall (C.child j c hc a u) (C.radius (j + 1)) ⊆ closedBall c (C.radius j) := by
  intro x hx
  have hclose := C.child_close j c hc a u
  have hr := C.radius_half j
  have hpos := C.radius_pos j
  have hx' : dist x (C.child j c hc a u) ≤ C.radius (j + 1) := hx
  change dist x c ≤ C.radius j
  have ht := dist_triangle x (C.child j c hc a u) c
  linarith

/-- Recursion builds finite labelled centres while retaining the invariant
that the entire current ball lies in the initial ball. -/
noncomputable def position : (j : ℕ) → C.Word j →
    {c : X // closedBall c (C.radius j) ⊆ closedBall C.origin (C.radius 0)}
  | 0, _ => ⟨C.origin, Subset.rfl⟩
  | j + 1, u =>
    let p := position j (C.parent j u)
    ⟨C.child j p.1 p.2 (C.kind j (C.parent j u)) (C.block j u),
      (C.child_ball_subset j p.1 p.2 _ _).trans p.2⟩

noncomputable def center (j : ℕ) (u : C.Word j) : X := (C.position j u).1

theorem center_succ (j : ℕ) (u : C.Word (j + 1)) :
    C.center (j + 1) u =
      C.child j (C.position j (C.parent j u)).1
        (C.position j (C.parent j u)).2
        (C.kind j (C.parent j u)) (C.block j u) := rfl

theorem center_child_close (j : ℕ) (u : C.Word (j + 1)) :
    dist (C.center (j + 1) u) (C.center j (C.parent j u)) ≤ C.radius j / 4 := by
  exact C.child_close j (C.position j (C.parent j u)).1
    (C.position j (C.parent j u)).2 _ _

theorem center_separated (j : ℕ) : ∀ u v : C.Word j, u ≠ v →
    4 * C.radius j ≤ dist (C.center j u) (C.center j v) := by
  induction j with
  | zero =>
    intro u v huv
    haveI : IsEmpty (Fin (addressLength C.ell 0)) := by
      rw [addressLength_zero]
      infer_instance
    exact (huv (Subsingleton.elim _ _)).elim
  | succ j ih =>
    intro u v huv
    by_cases hp : C.parent j u = C.parent j v
    · have hb : C.block j u ≠ C.block j v := fun hb => huv (C.split_injective j hp hb)
      have hs := C.child_separated j (C.position j (C.parent j u)).1
        (C.position j (C.parent j u)).2 (C.kind j (C.parent j u))
        (C.block j u) (C.block j v) hb
      simpa only [center, position, hp] using hs
    · have hs := ih _ _ hp
      have hu := C.center_child_close j u
      have hv := C.center_child_close j v
      have hr := C.radius_half j
      have hpos := C.radius_pos j
      have ht := dist_triangle (C.center j (C.parent j u))
        (C.center (j + 1) u) (C.center j (C.parent j v))
      have ht' := dist_triangle (C.center (j + 1) u)
        (C.center (j + 1) v) (C.center j (C.parent j v))
      rw [dist_comm (C.center j (C.parent j u)) (C.center (j + 1) u)] at ht
      linarith

/-- Assemble the recursively constructed centres into the closed tree theorem. -/
noncomputable def toTree : BallTree X where
  length := addressLength C.ell
  length_mono := addressLength_mono C.ell
  length_unbounded := fun k => ⟨k + 1, lt_of_lt_of_le (Nat.lt_succ_self k)
    (le_addressLength C.ell C.ell_pos (k + 1))⟩
  radius := C.radius
  radius_nonneg := fun j => (C.radius_pos j).le
  radius_zero := C.radius_zero
  center := C.center
  center_nested := by
    intro j b
    have h := C.center_child_close j (fun i => b i)
    have he : C.parent j (fun i => b i) = (fun i : Fin (addressLength C.ell j) => b i) := rfl
    rw [he] at h
    have hr := C.radius_half j
    have hp := C.radius_pos j
    linarith
  level_disjoint := by
    intro j u v huv
    exact BallTree.disjoint_balls_of_separated (C.radius_pos j)
      (C.center_separated j u v huv)

theorem ball_parent_subset (j : ℕ) (u : C.Word (j + 1)) :
    C.toTree.ball (j + 1) u ⊆ C.toTree.ball j (C.parent j u) := by
  exact C.child_ball_subset j (C.position j (C.parent j u)).1
    (C.position j (C.parent j u)).2 _ _

theorem ball_subset_initial (j : ℕ) (u : C.Word j) :
    C.toTree.ball j u ⊆ closedBall C.origin (C.radius 0) :=
  (C.position j u).2

theorem limitSet_subset_initial :
    C.toTree.limitSet ⊆ closedBall C.origin (C.radius 0) := by
  rintro x ⟨b, rfl⟩
  exact C.ball_subset_initial 0 _ (C.toTree.realize_mem b 0)

theorem center_mem_initial (j : ℕ) (u : C.Word j) :
    C.center j u ∈ closedBall C.origin (C.radius 0) := by
  apply C.ball_subset_initial j u
  simp [BallTree.ball, toTree, (C.radius_pos j).le]


end CloudRecipe

end DotProductSet
