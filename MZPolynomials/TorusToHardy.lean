/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.CirclePolynomials.PlancherelPolya
public import MZPolynomials.Reflection

/-!
# From families on the circle to families for the Hardy space

Section 3.2 of the paper: Theorem 3.2 and Theorem 1.2.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- The upper inequality in the proof of Theorem 3.2, for finite families of points of `A_{γ/n}`:
it follows from the upper inequality for the projections on the circle. -/
theorem exists_upper_of_torus {γ : ℝ} (hγ : 0 < γ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 * γ < n → ∀ (L : ℕ) (x : Fin L → ℂ),
      (∀ k, x k ∈ wideAnnulus γ n) →
      (∀ p : ℂ[X], p.natDegree ≤ n → ∑ k, ‖p.eval (circleProj (x k))‖ ^ 2 / n ≤
        B * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1) →
      ∀ p : ℂ[X], p.natDegree ≤ n → ∑ k, ‖p.eval (x k)‖ ^ 2 / n ≤
        C * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 := by
  sorry

/-- Theorem 3.2 for finite families of points, where points may be repeated. -/
theorem exists_mz_of_torus {γ : ℝ} (hγ : 0 < γ) {A : ℝ} (hA : 0 < A) (B : ℝ) :
    ∃ A' B' : ℝ, 0 < A' ∧ 0 < B' ∧ ∀ n : ℕ, 4 * γ < n → ∀ (L : ℕ) (x : Fin L → ℂ),
      (∀ k, x k ∈ wideAnnulus γ n) →
      (∀ p : ℂ[X], p.natDegree ≤ n →
        A * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 ≤
            ∑ k, ‖p.eval (circleProj (x k))‖ ^ 2 / n ∧
          ∑ k, ‖p.eval (circleProj (x k))‖ ^ 2 / n ≤
            B * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1) →
      ∀ p : ℂ[X], p.natDegree ≤ n →
        A' * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 ≤
            ∑ k, ‖p.eval (x k)‖ ^ 2 / ‖hardyKernelN n (x k) (x k)‖ ∧
          ∑ k, ‖p.eval (x k)‖ ^ 2 / ‖hardyKernelN n (x k) (x k)‖ ≤
            B' * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 := by
  sorry

/-- **Theorem 3.2**: if the points of `Λₙ` are in `A_{γ/n}`, the projection on the circle is
one-to-one on `Λₙ`, and the projected family is a Marcinkiewicz–Zygmund family for `𝒫ₙ` in `L²(𝕋)`,
then `(Λₙ)` is a Marcinkiewicz–Zygmund family for `𝒫ₙ` in `H²(𝔻)`. -/
theorem theorem3_2 {Λ : ℕ → Set ℂ} {γ : ℝ} (hγ : 0 < γ)
    (hΛ : ∀ n : ℕ, γ < n → Λ n ⊆ wideAnnulus γ n) (hinj : ∀ n : ℕ, γ < n → InjOn circleProj (Λ n))
    (h : IsMZTorus fun n ↦ circleProj '' Λ n) : IsMZHardy Λ := by
  sorry

/-- **Theorem 1.2**: moving the points `e^{iν}` of a Marcinkiewicz–Zygmund family for `𝒫ₙ` in
`L²(𝕋)` to points `ρ e^{iν}`, `1 - γ/n ≤ ρ < 1`, gives a Marcinkiewicz–Zygmund family for `𝒫ₙ` in
`H²(𝔻)`. -/
theorem theorem1_2 {L : ℕ → ℕ} {ν : ∀ n, Fin (L n) → ℝ}
    (hν : ∀ n, Function.Injective fun k ↦ Circle.exp (ν n k))
    (h : IsMZTorus fun n ↦ range fun k ↦ (Circle.exp (ν n k) : ℂ)) {γ : ℝ} (hγ : 0 < γ)
    {ρ : ∀ n, Fin (L n) → ℝ} (hρ : ∀ (n : ℕ) (k : Fin (L n)), 1 - γ / n ≤ ρ n k ∧ ρ n k < 1)
    (hρ0 : ∀ (n : ℕ) (k : Fin (L n)), 0 ≤ ρ n k) :
    (∀ n, (range fun k ↦ (ρ n k : ℂ) * Circle.exp (ν n k)) ⊆ annulus γ n) ∧
      IsMZHardy fun n ↦ range fun k ↦ (ρ n k : ℂ) * Circle.exp (ν n k) := by
  sorry

end MZPolynomials
