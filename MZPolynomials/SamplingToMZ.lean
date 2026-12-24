/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZPolynomials.SamplingSubset

/-!
# Sampling implies Marcinkiewicz–Zygmund inequalities

Section 2.4 of the paper: Theorem 2.11, which is also Theorem 1.1 (i).
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- **Theorem 2.11**, Theorem 1.1 (i): if `Λ` is a sampling set for `A²(𝔻)`, then for `γ` small
enough the sets `Λ ∩ B_{1 - γ/n}` are a Marcinkiewicz–Zygmund family for `𝒫ₙ`. -/
theorem theorem2_11 {Λ : Set ℂ} (h : IsSamplingBergman Λ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → IsMZBergman fun n ↦ Λ ∩ bulk γ n := by
  sorry

end MZPolynomials
