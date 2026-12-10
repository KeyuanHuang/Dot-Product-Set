# Null pinned dot product sets

English | [中文](README.zh-CN.md)

## Main result

For $E\subset\mathbb{R}^n$ and $x\in E$, define the **pinned dot product set** of $E$ at $x$ by
$$\Pi^x(E) := \lbrace x\cdot y: y\in E\rbrace.$$

This project formalizes in Lean 4 the following theorem:

> For every integer $n\ge 2$ there is a nonempty compact set $E\subset\mathbb{R}^n$ with
> 
> $$\dim_H E=(n+1)/2,\qquad \mathcal{H}^{(n+1)/2}(E)=0,$$
> 
> such that $\mathcal{L}^1(\Pi^x(E))=0$ for every $x\in E$.

## Background

Bright, Marshall and Senger [1] proved that if $E$ is Borel and $\dim_H E>(n+1)/2$, then $\mathcal{L}^1(\Pi^x(E))>0$ for all $x$ in a full-dimensional subset of $E$, and conjectured that $\dim_H E>n/2$ is sufficient to imply the existence of $x\in E$ with $\mathcal{L}^1(\Pi^x(E))>0$. This project shows that the condition $\dim_H E>(n+1)/2$ cannot be relaxed, and in particular, the conjecture fails in every dimension $n\ge 2$.

## Formalization and verification

- The main result is the theorem `DotProductSet.exists_counterexample` in
  [`DotProductSet/Main.lean`](DotProductSet/Main.lean):

  ```lean
  theorem exists_counterexample (n : ℕ) (hn : 2 ≤ n) :
      ∃ E : Set (EuclideanSpace ℝ (Fin n)), E.Nonempty ∧ IsCompact E ∧
        dimH E = ((((n : ℝ≥0) + 1) / 2 : ℝ≥0) : ℝ≥0∞) ∧
        Measure.hausdorffMeasure (((n : ℝ) + 1) / 2) E = 0 ∧
        ∀ x ∈ E, volume ((fun y => inner ℝ x y) '' E) = 0
  ```

  Its statement uses only Mathlib definitions.

- The theorem depends only on Lean's three standard axioms `propext`, `Classical.choice` and
  `Quot.sound`.

- Toolchain: Lean `v4.34.1`, Mathlib `d13f23b7`. To build:

  ```sh
  lake exe cache get
  lake build
  ```

## Acknowledgements

The construction and the Lean formalization were produced by generative AI (OpenAI's GPT-6 Astra and Anthropic's Claude Opus 5.5).

## License

This project is licensed under the [Apache License 2.0](LICENSE).

## References

1. P. Bright, C. Marshall and S. Senger, *Pinned dot product set estimates*,
   [arXiv:2412.17985](https://arxiv.org/abs/2412.17985); Res. Math. Sci. 13, Paper No. 9.
