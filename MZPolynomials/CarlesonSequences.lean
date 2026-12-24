/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sequences.Carleson
public import MZPolynomials.Separation

/-!
# Carleson sequences for polynomials

Theorem 2.10 of the paper, whose proof is omitted there. The natural scale at the point `z` for the
polynomials of degree `n` is `max (1/n) (1 - |z|)`.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- The scale `max (1/n) (1 - |z|)`. -/
@[expose] noncomputable def polyScale (n : ℕ) (z : ℂ) : ℝ := max (1 / n) (1 - ‖z‖)

/-- The scale is positive. -/
theorem polyScale_pos {n : ℕ} (hn : 1 ≤ n) (z : ℂ) : 0 < polyScale n z := by
  sorry

/-- The scale is a Lipschitz function with constant `1`. -/
theorem abs_polyScale_sub_le (n : ℕ) (z w : ℂ) : |polyScale n z - polyScale n w| ≤ ‖z - w‖ := by
  sorry

/-- Sufficiency at the natural scale: a bound `μ(B(z, c ω(z))) ≤ C ω(z)²`, `ω = polyScale n`, gives
the Carleson inequality for `𝒫ₙ`. -/
theorem exists_carleson_of_polyScale {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ≥0, ∀ (C : ℝ≥0) (n : ℕ), 1 ≤ n → ∀ μ : Measure ℂ,
      (∀ z ∈ ball (0 : ℂ) 1,
        μ (ball z (c * polyScale n z) ∩ ball 0 1) ≤ C * ENNReal.ofReal (polyScale n z ^ 2)) →
      ∀ p : ℂ[X], p.natDegree ≤ n →
        ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ^ 2 ∂μ ≤
          K * C * ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ^ 2 := by
  sorry

/-- Necessity at the natural scale. -/
theorem exists_polyScale_of_carleson :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ≥0, ∀ (C : ℝ≥0) (n : ℕ), 1 ≤ n → ∀ μ : Measure ℂ,
      (∀ p : ℂ[X], p.natDegree ≤ n → ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ^ 2 ∂μ ≤
        C * ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ^ 2) →
      ∀ z ∈ ball (0 : ℂ) 1,
        μ (ball z (c * polyScale n z) ∩ ball 0 1) ≤ K * C * ENNReal.ofReal (polyScale n z ^ 2) := by
  sorry

/-- **Theorem 2.10**: geometric description of the Carleson sequences for polynomials in the Bergman
space. -/
theorem theorem2_10 (μ : ℕ → Measure ℂ) :
    IsCarlesonSeq μ ↔ ∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ≥0, ∀ n : ℕ, 1 ≤ n →
      (∀ z ∈ bulk γ n,
        μ n (ball z ((1 - ‖z‖ ^ 2) / 2)) ≤ C * ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2)) ∧
      ∀ z ∈ annulus γ n, μ n (ball z (1 / n) ∩ ball 0 1) ≤ C * ENNReal.ofReal (1 / n ^ 2) := by
  sorry

/-- The upper Marcinkiewicz–Zygmund inequality for `Λ` is the Carleson inequality for the measure
`∑_{λ ∈ Λ} δ_λ / kₙ(λ, λ)` (after (22) in the paper). -/
theorem upperMZAt_iff_carleson (B : ℝ) (n : ℕ) {Λ : Set ℂ} (hΛ : Λ ⊆ ball 0 1) :
    UpperMZAt B n Λ ↔ ∀ p : ℂ[X], p.natDegree ≤ n →
      ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ^ 2
          ∂(Measure.sum fun a : Λ ↦ ‖bergmanKernelN n a a‖ₑ⁻¹ • Measure.dirac (a : ℂ)) ≤
        ENNReal.ofReal (B / Real.pi) * ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ^ 2 := by
  sorry

end MZPolynomials
