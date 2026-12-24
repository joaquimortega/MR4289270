/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZPolynomials.HardyKernels

/-!
# Reflection of the zeros of a polynomial

Lemma 3.3 of the paper, and its iteration in the proof of Theorem 3.2.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- The polynomial `p̃₁` of (37), with the zeros of `p` reflected into the closed disc: it has the
modulus of `p` on the circle, and (38) holds in the closed disc. -/
theorem exists_minimum_phase (p : ℂ[X]) :
    ∃ q : ℂ[X], q.natDegree ≤ p.natDegree ∧ (∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ = ‖p.eval z‖) ∧
      (∀ a ∈ q.roots, ‖a‖ ≤ 1) ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → ‖q.eval z‖ ≤ ‖p.eval z‖) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 0 → ‖q.eval z‖ ≤ ‖p.eval (1 / conj z)‖ := by
  sorry

/-- The point `μ = (1 + γ/(3n)) λ` if `|λ| ≤ 1`, and `μ = (1 + γ/(3n)) / λ̄` if `|λ| > 1`, of Step 1
of the proof of Lemma 3.3. -/
noncomputable def movePoint (γ : ℝ) (n : ℕ) (a : ℂ) : ℂ :=
  if ‖a‖ ≤ 1 then ((1 + γ / (3 * n) : ℝ) : ℂ) * a else ((1 + γ / (3 * n) : ℝ) : ℂ) / conj a

/-- The new point is in the smaller annulus `A_{3γ/(4n)}`. -/
theorem movePoint_mem {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 4 * γ < n) {a : ℂ}
    (ha : a ∈ wideAnnulus γ n) : movePoint γ n a ∈ wideAnnulus (3 * γ / 4) n := by
  sorry

/-- The new point has the same projection on the circle. -/
theorem circleProj_movePoint {γ : ℝ} (hγ : 0 < γ) (n : ℕ) {a : ℂ} (ha : a ≠ 0) :
    circleProj (movePoint γ n a) = circleProj a := by
  sorry

/-- **Lemma 3.3 (iii)** in a pointwise form: `p₁` is smaller at the new points than `p` at the old
ones, and its norm is comparable with that of `p`. -/
theorem exists_reflected {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 4 * γ < n) {p : ℂ[X]}
    (hp : p.natDegree ≤ n) :
    ∃ q : ℂ[X], q.natDegree ≤ n ∧
      Real.exp (-(2 * γ / 3)) * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 ≤
        Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ 2) 0 1 ∧
      Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ 2) 0 1 ≤
        Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 ∧
      ∀ a ∈ wideAnnulus γ n, ‖q.eval (movePoint γ n a)‖ ≤ ‖p.eval a‖ := by
  sorry

/-- **Lemma 3.3**. -/
theorem lemma3_3 {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 4 * γ < n) {s : Finset ℂ}
    (hs : (s : Set ℂ) ⊆ wideAnnulus γ n) (hinj : InjOn circleProj s) :
    ∃ t : Finset ℂ, (t : Set ℂ) ⊆ wideAnnulus (3 * γ / 4) n ∧ t.card = s.card ∧
      (∀ a ∈ s, ∃ b ∈ t, circleProj a = circleProj b) ∧
      ∀ p : ℂ[X], p.natDegree ≤ n → ∃ q : ℂ[X], q.natDegree ≤ n ∧
        Real.exp (-(2 * γ / 3)) * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 ≤
          Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ 2) 0 1 ∧
        (1 / n : ℝ) * ∑ b ∈ t, ‖q.eval b‖ ^ 2 ≤ (1 / n : ℝ) * ∑ a ∈ s, ‖p.eval a‖ ^ 2 := by
  sorry

/-- The limit polynomial `p_∞` in the proof of Theorem 3.2: it is smaller at the projected points
than `p` at the points of `A_{γ/n}`, and `‖p_∞‖² ≥ e^{-8γ/3} ‖p‖²`. -/
theorem exists_limit_polynomial {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 4 * γ < n) {p : ℂ[X]}
    (hp : p.natDegree ≤ n) :
    ∃ q : ℂ[X], q.natDegree ≤ n ∧
      Real.exp (-(8 * γ / 3)) * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 ≤
        Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ 2) 0 1 ∧
      ∀ a ∈ wideAnnulus γ n, ‖q.eval (circleProj a)‖ ≤ ‖p.eval a‖ := by
  sorry

end MZPolynomials
