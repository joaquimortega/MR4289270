/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.CirclePolynomials.Basic
public import MZPolynomials.HardyKernels
public import MZPolynomials.WeakLimits

/-!
# The example at the end of the paper

The family (43) and the last remarks of the paper, except the one on the weak limit in `ℂ`. Statement
(iii) of the example is not true for all the choices of `αₙ` allowed in the paper; it is true if and
only if `αₙ` stays away from `1`.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- The norm of a polynomial of degree less than `n`, by sampling at the `n`-th roots of unity. -/
theorem sum_roots_of_unity {n : ℕ} {p : ℂ[X]} (hp : p.degree < n) :
    (1 / n : ℝ) * ∑ k : Fin n, ‖p.eval (Complex.exp (2 * Real.pi * Complex.I * k / n))‖ ^ 2 =
      Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 := by
  sorry

/-- **Example (i)**: if `0 < αₙ < 1 - γ/n`, the points of the family in the annulus `C_{γ/n}` are
not a Marcinkiewicz–Zygmund family. -/
theorem example_i {γ : ℝ} {α : ℕ → ℝ} (hα : ∀ n, 0 < α n)
    (hα1 : ∀ᶠ n : ℕ in atTop, α n < 1 - γ / n) :
    ¬ IsMZHardy fun n ↦ exampleSet γ α n ∩ annulus γ n := by
  sorry

/-- **Example (ii)**: the projected family is not a Marcinkiewicz–Zygmund family in `L²(𝕋)`. -/
theorem example_ii {γ : ℝ} {α : ℕ → ℝ} (hα : ∀ n, 0 < α n) :
    ¬ IsMZTorus fun n ↦ circleProj '' exampleSet γ α n := by
  sorry

/-- **Example (iii)**, corrected: the family is a Marcinkiewicz–Zygmund family for `𝒫ₙ` in `H²(𝔻)`
if `αₙ → 0`; in the proof of the paper `αₙ = 1/n²`, and `αₙ = 0` for the modified set `Λ'ₙ`. -/
theorem example_iii {γ : ℝ} (hγ : 0 < γ) {α : ℕ → ℝ} (hα0 : Tendsto α atTop (𝓝 0)) :
    IsMZHardy (exampleSet γ α) := by
  sorry

/-- The exact condition: the family is a Marcinkiewicz–Zygmund family for `𝒫ₙ` in `H²(𝔻)` if and
only if the numbers `αₙ` stay away from `1`. -/
theorem example_iii_iff {γ : ℝ} (hγ : 0 < γ) {α : ℕ → ℝ} (hα : ∀ n, 0 < α n) (hα1 : ∀ n, α n < 1) :
    IsMZHardy (exampleSet γ α) ↔ ∃ a < 1, ∀ᶠ n in atTop, α n ≤ a := by
  sorry

/-- Example (iii) is false as it is printed, with the only condition `0 < αₙ < 1 - γ/n`. -/
theorem example_iii_printed_false {γ : ℝ} (hγ : 0 < γ) :
    ∃ α : ℕ → ℝ, (∀ n, 0 < α n) ∧ (∀ n : ℕ, γ < n → α n < 1 - γ / n) ∧
      ¬ IsMZHardy (exampleSet γ α) := by
  sorry

/-- The weak limit in the disc of the family of the example is `{0}` if `αₙ → 0`. -/
theorem example_weaklyConverges {γ : ℝ} {α : ℕ → ℝ}
    (hα0 : Tendsto α atTop (𝓝 0)) : WeaklyConverges (exampleSet γ α) {0} := by
  sorry

/-- The set `{0}` is not PT-sampling. -/
theorem not_isPTSampling_singleton (a : ℝ) : ¬ IsPTSampling a {0} := by
  sorry

end MZPolynomials
