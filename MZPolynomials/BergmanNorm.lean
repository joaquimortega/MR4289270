/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.Polar
public import MZPolynomials.Defs

/-!
# Basic facts on the Bergman space

Section 2.1 of the paper: the norm in terms of the Taylor coefficients (6), the mass of a polynomial
in a disc (7), the inequalities (8), Corollary 2.1, and the density of the polynomials.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- The lower bound in (8): `e^{-2γ} ≤ (1 - γ/n)ⁿ` for `n ≥ 2γ`. -/
theorem exp_neg_two_mul_le_pow {γ : ℝ} {n : ℕ} (hγ : 0 ≤ γ) (hn : 2 * γ ≤ n) :
    Real.exp (-(2 * γ)) ≤ (1 - γ / n) ^ n := by
  sorry

/-- The upper bound in (8): `(1 - γ/n)ⁿ ≤ e^{-γ}` for `n ≥ γ`. -/
theorem pow_le_exp_neg {γ : ℝ} {n : ℕ} (hn : γ ≤ n) : (1 - γ / n) ^ n ≤ Real.exp (-γ) := by
  sorry

/-- The integral of `|f|²` in a disc centred at `0`, in terms of the Taylor coefficients. -/
theorem setLIntegral_ball_of_hasSum {a : ℕ → ℂ} {f : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun k ↦ a k * z ^ k) (f z)) :
    ∫⁻ z in ball (0 : ℂ) R, ‖f z‖ₑ ^ 2 =
      ENNReal.ofReal Real.pi *
        ∑' k : ℕ, ‖a k‖ₑ ^ 2 * ENNReal.ofReal (R ^ (2 * k + 2) / (k + 1)) := by
  sorry

/-- The norm of the Bergman space in terms of the Taylor coefficients, (6). -/
theorem bergmanSq_of_hasSum {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k ↦ a k * z ^ k) (f z)) :
    bergmanSq f = ∑' k : ℕ, ‖a k‖ₑ ^ 2 / ((k : ℝ≥0∞) + 1) := by
  sorry

/-- The norm of a polynomial on a disc `B_ρ`, any `ρ ≥ 0` (before (7) in the paper). -/
theorem setLIntegral_ball_eval (p : ℂ[X]) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫⁻ z in ball (0 : ℂ) ρ, ‖p.eval z‖ₑ ^ 2 =
      ENNReal.ofReal (Real.pi * ∑ k ∈ Finset.range (p.natDegree + 1),
        ‖p.coeff k‖ ^ 2 * ρ ^ (2 * k + 2) / (k + 1)) := by
  sorry

/-- The Bergman norm of a polynomial in terms of its coefficients. -/
theorem bergmanSq_eval (p : ℂ[X]) :
    bergmanSq (fun z ↦ p.eval z) =
      ENNReal.ofReal (∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ ^ 2 / (k + 1)) := by
  sorry

/-- Polynomials belong to the Bergman space. -/
theorem memBergman_eval (p : ℂ[X]) : MemBergman fun z ↦ p.eval z := by
  sorry

/-- Inequality (7): the mass of a polynomial of degree at most `n` in the disc `B_ρ`, `ρ ≤ 1`. -/
theorem pow_mul_bergmanSq_le {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) :
    ENNReal.ofReal (ρ ^ (2 * n + 2)) * bergmanSq (fun z ↦ p.eval z) ≤
      (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z in ball (0 : ℂ) ρ, ‖p.eval z‖ₑ ^ 2 := by
  sorry

/-- The counterpart of (7) for a disc larger than the unit disc. It is needed in the proof of
Theorem 2.9, since the discs `B(λ, 1/n)` are not contained in the unit disc. -/
theorem setLIntegral_ball_le_pow_mul_bergmanSq {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) {ρ : ℝ}
    (hρ : 1 ≤ ρ) :
    (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z in ball (0 : ℂ) ρ, ‖p.eval z‖ₑ ^ 2 ≤
      ENNReal.ofReal (ρ ^ (2 * n + 2)) * bergmanSq fun z ↦ p.eval z := by
  sorry

/-- **Corollary 2.1**, first inequality: the mass of a polynomial near the boundary. -/
theorem corollary2_1 {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : γ ≤ n) {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z in annulus γ n, ‖p.eval z‖ₑ ^ 2 ≤
      ENNReal.ofReal (1 - (1 - γ / n) ^ (2 * n + 2)) * bergmanSq fun z ↦ p.eval z := by
  sorry

/-- **Corollary 2.1**, second inequality. -/
theorem corollary2_1_const {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 2 * γ < n) :
    1 - (1 - γ / n) ^ (2 * n + 2) ≤ 1 - Real.exp (-(4 * γ)) / 4 := by
  sorry

/-- **Corollary 2.1**, last part: for small `γ` the mass near the boundary is small, uniformly in
the degree. -/
theorem corollary2_1_small {ε : ℝ} (hε : 0 < ε) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ n : ℕ, 1 ≤ n → ∀ p : ℂ[X], p.natDegree ≤ n →
      (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z in annulus γ n, ‖p.eval z‖ₑ ^ 2 ≤
        ENNReal.ofReal ε * bergmanSq fun z ↦ p.eval z := by
  sorry

/-- `|f + g|² ≤ 2 |f|² + 2 |g|²` for the Bergman norm. -/
theorem bergmanSq_add_le {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    bergmanSq (fun z ↦ f z + g z) ≤ 2 * bergmanSq f + 2 * bergmanSq g := by
  sorry

/-- The polynomials are dense in the Bergman space. -/
theorem exists_polynomial_bergmanSq_sub_lt {f : ℂ → ℂ} (hf : MemBergman f) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], bergmanSq (fun z ↦ f z - p.eval z) < ENNReal.ofReal ε := by
  sorry

end MZPolynomials
