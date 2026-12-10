import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

namespace DotProductSet.Schedule

/-!
# The designated-ball schedule

At the zero-based transition `j` (which builds level `j + 1` from level `j`) one
ball of level `level j ≤ j` is designated. A ball of level `ℓ` is identified with
its binary label; the designated label consists of the first binary digits of
`tag j`. Every pair `(level, tag)` recurs at arbitrarily late transitions, so
every ball is designated infinitely often.
-/

/-- Level of the designated ball at transition `j`. -/
def level (j : ℕ) : ℕ := (Nat.unpair j).1

/-- The designated label is read from the binary digits of `tag j`. -/
def tag (j : ℕ) : ℕ := (Nat.unpair (Nat.unpair j).2).1

/-- The designated ball has already been constructed at transition `j`. -/
theorem level_le (j : ℕ) : level j ≤ j := Nat.unpair_left_le j

/-- Every level and every tag recur at arbitrarily late transitions. -/
theorem recurrent (ℓ m J : ℕ) : ∃ j, J ≤ j ∧ level j = ℓ ∧ tag j = m := by
  refine ⟨Nat.pair ℓ (Nat.pair m J), ?_, ?_, ?_⟩
  · exact (Nat.right_le_pair m J).trans (Nat.right_le_pair ℓ _)
  · simp [level, Nat.unpair_pair]
  · simp [tag, Nat.unpair_pair]

/-- Every finite binary word is an initial segment of the digits of some tag. -/
theorem exists_tag (b : ℕ → Bool) :
    ∀ n : ℕ, ∃ m : ℕ, m < 2 ^ n ∧ ∀ i < n, m.testBit i = b i
  | 0 => ⟨0, by norm_num, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1 => by
    obtain ⟨m, hm, h⟩ := exists_tag b n
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    cases hb : b n with
    | false =>
      refine ⟨m, by omega, ?_⟩
      intro i hi
      by_cases hin : i < n
      · exact h i hin
      · have hi' : i = n := by omega
        subst hi'
        rw [hb]
        exact Nat.testBit_lt_two_pow hm
    | true =>
      refine ⟨2 ^ n + m, by omega, ?_⟩
      intro i hi
      by_cases hin : i < n
      · rw [Nat.testBit_two_pow_add_gt hin]
        exact h i hin
      · have hi' : i = n := by omega
        subst hi'
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hm, hb]
        rfl

#print axioms level_le
#print axioms recurrent
#print axioms exists_tag

end DotProductSet.Schedule
