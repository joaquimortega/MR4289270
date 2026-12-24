/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZPolynomials.HardyKernels

/-!
# There are no sampling sets for the Hardy space

The remark of the introduction and of Section 3.2 of the paper (Thomas; Duren and Schuster).
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- A finite Blaschke product: norm `1` in `H²(𝔻)`, bounded by `1` in the disc, and zero at the
given points. -/
theorem exists_blaschke (s : Finset ℂ) (hs : ∀ a ∈ s, ‖a‖ < 1) :
    ∃ f : ℂ → ℂ, MemHardy f ∧ hardySq f = 1 ∧ (∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ ≤ 1) ∧
      ∀ a ∈ s, f a = 0 := by
  sorry

/-- **There are no sampling sets for `H²(𝔻)`**. -/
theorem not_isSamplingHardy (Λ : Set ℂ) : ¬ IsSamplingHardy Λ := by
  sorry

end MZPolynomials
