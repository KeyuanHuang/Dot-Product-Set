# 零测度的钉点内积集

[English](README.md) | 中文

## 主要结果

对 $E\subset\mathbb{R}^n$ 和 $x\in E$，定义 $E$ 在 $x$ 处的**钉点内积集**为
$$\Pi^x(E) := \lbrace x\cdot y: y\in E\rbrace.$$

本项目用 Lean 4 形式化了如下定理：

> 对每个整数 $n\ge 2$，存在非空紧集 $E\subset\mathbb{R}^n$，满足
> 
> $$\dim_H E=(n+1)/2,\qquad \mathcal{H}^{(n+1)/2}(E)=0,$$
> 
> 并且对每个 $x\in E$ 有 $\mathcal{L}^1(\Pi^x(E))=0$。

## 背景

Bright、Marshall 和 Senger [1] 证明了：若 $E$ 是 Borel 集且 $\dim_H E>(n+1)/2$，则对 $E$ 的某个满维子集中的所有 $x$ 有 $\mathcal{L}^1(\Pi^x(E))>0$。他们还猜想 $\dim_H E>n/2$ 就足以保证存在 $x\in E$ 使 $\mathcal{L}^1(\Pi^x(E))>0$。本项目说明条件 $\dim_H E>(n+1)/2$ 不能放宽；特别地，该猜想在每个维数 $n\ge 2$ 都不成立。

## 形式化与核验

- 主要结果是 [`DotProductSet/Main.lean`](DotProductSet/Main.lean) 中的定理
  `DotProductSet.exists_counterexample`：

  ```lean
  theorem exists_counterexample (n : ℕ) (hn : 2 ≤ n) :
      ∃ E : Set (EuclideanSpace ℝ (Fin n)), E.Nonempty ∧ IsCompact E ∧
        dimH E = ((((n : ℝ≥0) + 1) / 2 : ℝ≥0) : ℝ≥0∞) ∧
        Measure.hausdorffMeasure (((n : ℝ) + 1) / 2) E = 0 ∧
        ∀ x ∈ E, volume ((fun y => inner ℝ x y) '' E) = 0
  ```

  其陈述只用到 Mathlib 的定义。

- 该定理只依赖 Lean 的三条标准公理 `propext`、`Classical.choice` 和 `Quot.sound`。

- 工具链：Lean `v4.34.1`，Mathlib `d13f23b7`。构建：

  ```sh
  lake exe cache get
  lake build
  ```

## 致谢

本项目的构造与 Lean 形式化由生成式 AI（OpenAI 的 GPT-6 Astra 和 Anthropic 的 Claude Opus 5.5）完成。

## 许可证

本项目采用 [Apache License 2.0](LICENSE) 许可证。

## 参考文献

1. P. Bright, C. Marshall and S. Senger, *Pinned dot product set estimates*,
   [arXiv:2412.17985](https://arxiv.org/abs/2412.17985); Res. Math. Sci. 13, Paper No. 9.
