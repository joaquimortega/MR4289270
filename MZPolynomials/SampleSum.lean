/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZPolynomials.Defs

/-!
# Sampling sums

Elementary properties of the sums `∑_{λ ∈ Λ} |f(λ)|² / K(λ, λ)`.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

variable {K K' : ℂ → ℂ → ℂ} {Λ Λ' : Set ℂ} {f g : ℂ → ℂ}

/-- Sampling sums are monotone in the set of points. -/
theorem sampleSum_mono (h : Λ ⊆ Λ') : sampleSum K Λ f ≤ sampleSum K Λ' f := by
  sorry

/-- Sampling sums only depend on the values of the function at the points. -/
theorem sampleSum_congr (h : EqOn f g Λ) : sampleSum K Λ f = sampleSum K Λ g := by
  sorry

/-- Comparison of the sums for two kernels: a smaller kernel gives a larger sum. -/
theorem sampleSum_le_mul_of_kernel_le {c : ℝ} (hc : 0 < c)
    (h : ∀ a ∈ Λ, c * ‖K a a‖ ≤ ‖K' a a‖) :
    sampleSum K' Λ f ≤ ENNReal.ofReal c⁻¹ * sampleSum K Λ f := by
  sorry

/-- The sum over a union is at most the sum of the sums. -/
theorem sampleSum_union_le : sampleSum K (Λ ∪ Λ') f ≤ sampleSum K Λ f + sampleSum K Λ' f := by
  sorry

/-- The sum over a finite union is at most the sum of the sums. -/
theorem sampleSum_iUnion_le {ι : Type*} [Fintype ι] (Λs : ι → Set ℂ) :
    sampleSum K (⋃ i, Λs i) f ≤ ∑ i, sampleSum K (Λs i) f := by
  sorry

/-- `|f + g|² ≤ 2 |f|² + 2 |g|²` for sampling sums. -/
theorem sampleSum_add_le :
    sampleSum K Λ (fun z ↦ f z + g z) ≤ 2 * sampleSum K Λ f + 2 * sampleSum K Λ g := by
  sorry

/-- If every term of a sampling sum is at least `c`, the sum is at least `c` times the number of
points. -/
theorem mul_encard_le_sampleSum {c : ℝ≥0∞} (h : ∀ a ∈ Λ, c ≤ ‖f a‖ₑ ^ 2 / ‖K a a‖ₑ) :
    c * (Λ.encard : ℝ≥0∞) ≤ sampleSum K Λ f := by
  sorry

/-- The sampling sum of a finite set, as a sum of real numbers. -/
theorem sampleSum_coe_finset (s : Finset ℂ) (h : ∀ a ∈ s, K a a ≠ 0) :
    sampleSum K (s : Set ℂ) f = ENNReal.ofReal (∑ a ∈ s, ‖f a‖ ^ 2 / ‖K a a‖) := by
  sorry

end MZPolynomials
