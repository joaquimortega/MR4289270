/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZPolynomials.Separation

/-!
# Sampling sets contain separated sampling sets

Lemma 2.5 of the paper, which is quoted there from Seip.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- The oscillation of `f / √k` in a small disc is controlled by the `L²` norm in a larger one. -/
theorem exists_oscillation_le :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 → ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
      ∀ a b : ℂ, ‖a‖ < 1 → ‖b - a‖ ≤ ε * (1 - ‖a‖) →
        ‖((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * f a - ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) * f b‖ₑ ^ 2 ≤
          ENNReal.ofReal (C * ε ^ 2) * ∫⁻ z in ball a ((1 - ‖a‖) / 2), ‖f z‖ₑ ^ 2 := by
  sorry

/-- **Lemma 2.5** (Seip): a sampling set for `A²(𝔻)` contains a uniformly discrete set which is also
a sampling set. -/
theorem lemma2_5 {Λ : Set ℂ} (h : IsSamplingBergman Λ) :
    ∃ Λ' ⊆ Λ, IsUniformlyDiscrete Λ' ∧ IsSamplingBergman Λ' := by
  sorry

end MZPolynomials
