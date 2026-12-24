/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZPolynomials.CarlesonSequences
public import MZPolynomials.UpperMZ

/-!
# The first Bergman metric

The Remark after Theorem 2.10: the geometric conditions in terms of the discs `Dₙ(z, r)` of the
metric `kₙ(z, z) ds²`.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- The density of the metric is comparable with the inverse of the natural scale. -/
theorem exists_sqrt_kernel_comparable :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ n : ℕ, 1 ≤ n → ∀ z ∈ ball (0 : ℂ) 1,
      a / polyScale n z ≤ √‖bergmanKernelN n z z‖ ∧
        √‖bergmanKernelN n z z‖ ≤ b / polyScale n z := by
  sorry

/-- Every disc of the metric is contained in a Euclidean disc of comparable size. -/
theorem exists_bergmanDisc_subset :
    ∃ a : ℝ, 0 < a ∧ ∀ r : ℝ, 0 < r → ∀ n : ℕ, 1 ≤ n → ∀ z ∈ ball (0 : ℂ) 1,
      bergmanDisc n z r ⊆ closedBall z ((Real.exp (r / a) - 1) * polyScale n z) ∩ ball 0 1 := by
  sorry

/-- Every disc of the metric contains the part in the unit disc of a Euclidean disc of comparable
size. -/
theorem exists_subset_bergmanDisc {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ z ∈ ball (0 : ℂ) 1,
      ball z (c * polyScale n z) ∩ ball 0 1 ⊆ bergmanDisc n z r := by
  sorry

/-- **Remark after Theorem 2.10**: `(μₙ)` is a Carleson sequence if and only if
`μₙ(Dₙ(z, r)) ≤ C |Dₙ(z, r)|` for some `r > 0`. -/
theorem isCarlesonSeq_iff_bergmanDisc (μ : ℕ → Measure ℂ) :
    IsCarlesonSeq μ ↔ ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0, ∀ n : ℕ, 1 ≤ n → ∀ z ∈ ball (0 : ℂ) 1,
      μ n (bergmanDisc n z r) ≤ C * volume (bergmanDisc n z r) := by
  sorry

/-- **Remark after Theorem 2.10**: the conditions of Theorem 2.9 (ii) are equivalent to
`#(Λₙ ∩ Dₙ(z, r)) ≤ C` for some `r > 0`. -/
theorem upperMZ_iff_bergmanDisc {Λ : ℕ → Set ℂ} (hΛ : ∀ n, Λ n ⊆ ball 0 1) :
    (∃ B : ℝ, 0 < B ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, UpperMZAt B n (Λ n)) ↔
      ∃ r : ℝ, 0 < r ∧ ∃ C n₀ : ℕ, ∀ n ≥ n₀, ∀ z ∈ ball (0 : ℂ) 1,
        (Λ n ∩ bergmanDisc n z r).encard ≤ C := by
  sorry

end MZPolynomials
