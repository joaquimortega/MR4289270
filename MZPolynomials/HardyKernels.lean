/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZPolynomials.BergmanNorm
public import MZPolynomials.SampleSum

/-!
# Basic facts on the Hardy space

Section 3.1 of the paper: the norm in terms of the coefficients, dilations (30), the kernels (31)
and (32), and Lemma 3.1. -/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- The norm of `H²(𝔻)` in terms of the Taylor coefficients, (29). -/
theorem hardySq_of_hasSum {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k ↦ a k * z ^ k) (f z)) :
    hardySq f = ∑' k : ℕ, ‖a k‖ₑ ^ 2 := by
  sorry

/-- The norm (28) of a polynomial is its mean over the unit circle. -/
theorem hardySq_eval_eq_circleAverage (p : ℂ[X]) :
    hardySq (fun z ↦ p.eval z) =
      ENNReal.ofReal (Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1) := by
  sorry

/-- The mean of a polynomial over a circle centred at `0`, in terms of the coefficients. -/
theorem circleAverage_norm_eval_sq (p : ℂ[X]) (ρ : ℝ) :
    Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 ρ =
      ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ ^ 2 * ρ ^ (2 * k) := by
  sorry

/-- Polynomials belong to the Hardy space. -/
theorem memHardy_eval (p : ℂ[X]) : MemHardy fun z ↦ p.eval z := by
  sorry

/-- The estimate before (30): dilations of the polynomials of degree at most `n`. -/
theorem circleAverage_dilation {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) :
    ρ ^ (2 * n) * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 ≤
        Real.circleAverage (fun z ↦ ‖p.eval (ρ * z)‖ ^ 2) 0 1 ∧
      Real.circleAverage (fun z ↦ ‖p.eval (ρ * z)‖ ^ 2) 0 1 ≤
        Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 := by
  sorry

/-- Inequality (30). -/
theorem circleAverage_dilation_exp {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 2 * γ < n) {p : ℂ[X]}
    (hp : p.natDegree ≤ n) :
    Real.exp (-(4 * γ)) * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 ≤
      Real.circleAverage (fun z ↦ ‖p.eval ((1 - γ / n : ℝ) * z)‖ ^ 2) 0 1 := by
  sorry

/-- The closed form (31) of the kernel of `𝒫ₙ`. -/
theorem hardyKernelN_eq (n : ℕ) {z w : ℂ} (h : z * conj w ≠ 1) :
    hardyKernelN n z w = (1 - (z * conj w) ^ (n + 1)) / (1 - z * conj w) := by
  sorry

/-- `kₙ` is the reproducing kernel of `𝒫ₙ` in the Hardy space. -/
theorem hardyKernelN_reproducing {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (w : ℂ) :
    p.eval w = Real.circleAverage (fun z ↦ p.eval z * conj (hardyKernelN n z w)) 0 1 := by
  sorry

/-- `k` is the reproducing kernel (32) of the Hardy space: for a function that is holomorphic in the
disc the scalar product over the circle of radius `r < 1` is `f (r² w)`, and `r → 1` gives `f w`. -/
theorem circleAverage_mul_conj_hardyKernel {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {w : ℂ} (hw : ‖w‖ < 1) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Real.circleAverage (fun z ↦ f z * conj (hardyKernel z w)) 0 r = f (r ^ 2 * w) := by
  sorry

/-- `kₙ → k` pointwise in the disc. -/
theorem tendsto_hardyKernelN {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    Tendsto (fun n ↦ hardyKernelN n z w) atTop (𝓝 (hardyKernel z w)) := by
  sorry

/-- The kernel of `𝒫ₙ` on the diagonal, as a real sum. -/
theorem norm_hardyKernelN_self (n : ℕ) (z : ℂ) :
    ‖hardyKernelN n z z‖ = ∑ k ∈ Finset.range (n + 1), ‖z‖ ^ (2 * k) := by
  sorry

/-- The kernel of `𝒫ₙ` is at least `1` on the diagonal. -/
theorem one_le_norm_hardyKernelN_self (n : ℕ) (z : ℂ) : 1 ≤ ‖hardyKernelN n z z‖ := by
  sorry

/-- The kernel of the Hardy space on the diagonal. -/
theorem norm_hardyKernel_self {z : ℂ} (hz : ‖z‖ < 1) : ‖hardyKernel z z‖ = 1 / (1 - ‖z‖ ^ 2) := by
  sorry

/-- The pointwise estimate `|p(w)|² ≤ kₙ(w, w) ‖p‖²`. -/
theorem norm_eval_sq_le_hardy {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (w : ℂ) :
    ‖p.eval w‖ ^ 2 ≤ ‖hardyKernelN n w w‖ * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 := by
  sorry

/-- **Lemma 3.1**, (34): the kernel of `𝒫ₙ` is comparable with `n` in the annulus `A_{γ/n}`. -/
theorem lemma3_1 {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 2 * γ < n) {z : ℂ} (hz : z ∈ wideAnnulus γ n) :
    (1 - Real.exp (-(2 * γ))) / (2 * γ) * n ≤ ‖hardyKernelN n z z‖ ∧
      ‖hardyKernelN n z z‖ ≤ Real.exp (4 * γ) / γ * n := by
  sorry

/-- **Lemma 3.1**, (35): in the annulus `A_{γ/n}` one can use the weight `1/n`. -/
theorem lemma3_1_sum {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 2 * γ < n) {Λ : Set ℂ}
    (hΛ : Λ ⊆ wideAnnulus γ n) (f : ℂ → ℂ) :
    ENNReal.ofReal ((1 - Real.exp (-(2 * γ))) / (2 * γ)) * sampleSum (hardyKernelN n) Λ f ≤
        ∑' a : Λ, ‖f a‖ₑ ^ 2 / n ∧
      ∑' a : Λ, ‖f a‖ₑ ^ 2 / n ≤
        ENNReal.ofReal (Real.exp (4 * γ) / γ) * sampleSum (hardyKernelN n) Λ f := by
  sorry

end MZPolynomials
