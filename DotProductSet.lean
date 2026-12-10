import DotProductSet.Main

/-!
# Compact sets of dimension (n+1)/2 with null pinned dot-product sets

For every integer `n ≥ 2`, `DotProductSet.exists_counterexample` gives a nonempty compact
set `E ⊆ EuclideanSpace ℝ (Fin n)` with `dimH E = (n+1)/2` and zero `(n+1)/2`-dimensional
Hausdorff measure, such that for every `x ∈ E` the set `{inner ℝ x y | y ∈ E}` has
Lebesgue measure zero. The case `n = 2` is the planar `3/2` case.

`lake build` prints the axioms of the main theorem. Output of the last verified build:

'DotProductSet.exists_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/

#print axioms DotProductSet.exists_counterexample
