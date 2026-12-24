/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZPolynomials.BergmanNorm
public import MZPolynomials.SampleSum

/-!
# The Bergman kernels

Section 2.2 of the paper: the reproducing kernels (9) and (10), their comparison on the diagonal
(Lemma 2.2) and near the diagonal (Lemma 2.3).
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-! ### The kernels -/

/-- The closed form (9) of the kernel of `𝒫ₙ`. -/
theorem bergmanKernelN_eq (n : ℕ) {z w : ℂ} (h : z * conj w ≠ 1) :
    bergmanKernelN n z w =
      (1 + (n + 1) * (z * conj w) ^ (n + 2) - (n + 2) * (z * conj w) ^ (n + 1)) /
        (1 - z * conj w) ^ 2 := by
  sorry

/-- `kₙ` is the reproducing kernel of `𝒫ₙ` in the Bergman space. -/
theorem bergmanKernelN_reproducing {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (w : ℂ) :
    p.eval w = (Real.pi : ℂ)⁻¹ *
      ∫ z in ball (0 : ℂ) 1, p.eval z * conj (bergmanKernelN n z w) := by
  sorry

/-- `k` is the reproducing kernel of the Bergman space. -/
theorem bergmanKernel_reproducing {f : ℂ → ℂ} (hf : MemBergman f) {w : ℂ} (hw : ‖w‖ < 1) :
    f w = (Real.pi : ℂ)⁻¹ * ∫ z in ball (0 : ℂ) 1, f z * conj (bergmanKernel z w) := by
  sorry

/-- The kernel of `𝒫ₙ` on the diagonal, as a real sum. -/
theorem norm_bergmanKernelN_self (n : ℕ) (z : ℂ) :
    ‖bergmanKernelN n z z‖ = ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * ‖z‖ ^ (2 * k) := by
  sorry

/-- The kernel of `𝒫ₙ` is at least `1` on the diagonal. -/
theorem one_le_norm_bergmanKernelN_self (n : ℕ) (z : ℂ) : 1 ≤ ‖bergmanKernelN n z z‖ := by
  sorry

/-- In the closed unit disc the kernel of `𝒫ₙ` is at most `(n+1)(n+2)/2`. -/
theorem norm_bergmanKernelN_self_le (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖bergmanKernelN n z z‖ ≤ (n + 1) * (n + 2) / 2 := by
  sorry

/-- The Bergman kernel on the diagonal. -/
theorem norm_bergmanKernel_self (z : ℂ) :
    ‖bergmanKernel z z‖ = 1 / (1 - ‖z‖ ^ 2) ^ 2 := by
  sorry

/-- `kₙ(z, z) ≤ k(z, z)` in the disc. -/
theorem norm_bergmanKernelN_self_le_bergmanKernel (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖bergmanKernelN n z z‖ ≤ ‖bergmanKernel z z‖ := by
  sorry

/-- `kₙ → k` pointwise in the disc. -/
theorem tendsto_bergmanKernelN {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    Tendsto (fun n ↦ bergmanKernelN n z w) atTop (𝓝 (bergmanKernel z w)) := by
  sorry

/-- The normalized kernel is a polynomial of degree at most `n`. -/
theorem exists_polynomial_eq_normKernelN (n : ℕ) (w : ℂ) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z, p.eval z = normKernelN n z w := by
  sorry

/-- The normalized kernel has norm `1`. -/
theorem bergmanSq_normKernelN (n : ℕ) (w : ℂ) : bergmanSq (fun z ↦ normKernelN n z w) = 1 := by
  sorry

/-- The normalized kernel of the whole space has norm `1`. -/
theorem bergmanSq_bergmanKernel {w : ℂ} (hw : ‖w‖ < 1) :
    MemBergman (fun z ↦ (1 - ‖w‖ ^ 2 : ℝ) * bergmanKernel z w) ∧
      bergmanSq (fun z ↦ (1 - ‖w‖ ^ 2 : ℝ) * bergmanKernel z w) = 1 := by
  sorry

/-- The pointwise estimate `|p(w)|² ≤ kₙ(w, w) ‖p‖²`. -/
theorem enorm_eval_sq_le {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (w : ℂ) :
    ‖p.eval w‖ₑ ^ 2 ≤ ‖bergmanKernelN n w w‖ₑ * bergmanSq fun z ↦ p.eval z := by
  sorry

/-! ### Lemma 2.2 -/

/-- The constant `c_γ = 1 - e^{-2γ} (1 + 2γ)` of Lemma 2.2 is positive. -/
theorem kernelConst_pos {γ : ℝ} (hγ : 0 < γ) : 0 < 1 - Real.exp (-(2 * γ)) * (1 + 2 * γ) := by
  sorry

/-- **Lemma 2.2 (i)**: in the bulk the kernel of `𝒫ₙ` is comparable with the kernel of the whole
space. The paper asks for `n ≥ n_γ`; this is not needed. -/
theorem lemma2_2_i {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ 1 - γ / n) :
    (1 - Real.exp (-(2 * γ)) * (1 + 2 * γ)) * ‖bergmanKernel z z‖ ≤ ‖bergmanKernelN n z z‖ ∧
      ‖bergmanKernelN n z z‖ ≤ ‖bergmanKernel z z‖ ∧
      ‖bergmanKernel z z‖ = 1 / (1 - ‖z‖ ^ 2) ^ 2 := by
  sorry

/-- **Lemma 2.2 (ii)**: in the annulus the kernel of `𝒫ₙ` is comparable with `n²`. -/
theorem lemma2_2_ii {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : max γ 3 < n) {z : ℂ}
    (hz : z ∈ annulus γ n) :
    Real.exp (-(4 * γ)) / 4 * n ^ 2 ≤ ‖bergmanKernelN n z z‖ ∧ ‖bergmanKernelN n z z‖ ≤ n ^ 2 := by
  sorry

/-- The lower bound of Lemma 2.2 (ii) for all `n > γ`. -/
theorem lemma2_2_ii_lower {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : γ < n) {z : ℂ}
    (hz : z ∈ annulus γ n) :
    Real.exp (-(4 * γ)) / 4 * n ^ 2 ≤ ‖bergmanKernelN n z z‖ := by
  sorry

/-! ### Lemma 2.3 -/

/-- **Lemma 2.3 (i)**, corrected: `γ₀ = 4`, with the printed lower constant `1/4`, and with `5` in
place of the printed `9/4`, which is not right for any `γ₀`: see
`lemma2_3_i_upper_printed_false`. -/
theorem lemma2_3_i {n : ℕ} (hn : 1 ≤ n) {w z : ℂ} (hw : w ∈ bulk 4 n)
    (hz : z ∈ ball w ((1 - ‖w‖ ^ 2) / 2)) :
    1 / (4 * (1 - ‖w‖ ^ 2)) ≤ ‖normKernelN n z w‖ ∧
      ‖normKernelN n z w‖ ≤ 5 / (1 - ‖w‖ ^ 2) := by
  sorry

/-- Lemma 2.3 (i) for `γ₀ = 3`, the value of the paper, with other constants. -/
theorem lemma2_3_i_three {n : ℕ} (hn : 1 ≤ n) {w z : ℂ} (hw : w ∈ bulk 3 n)
    (hz : z ∈ ball w ((1 - ‖w‖ ^ 2) / 2)) :
    1 / (5 * (1 - ‖w‖ ^ 2)) ≤ ‖normKernelN n z w‖ ∧
      ‖normKernelN n z w‖ ≤ 7 / (1 - ‖w‖ ^ 2) := by
  sorry

/-- The upper bound of Lemma 2.3 (i) is false with the printed constant `9/4`, whatever `γ₀` is. -/
theorem lemma2_3_i_upper_printed_false :
    ¬ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ n : ℕ, 1 ≤ n → ∀ w ∈ bulk γ₀ n, ∀ z ∈ ball w ((1 - ‖w‖ ^ 2) / 2),
      ‖normKernelN n z w‖ ≤ 9 / (4 * (1 - ‖w‖ ^ 2)) := by
  sorry

/-- Lemma 2.3 (i) is false as it is printed. -/
theorem lemma2_3_i_printed_false :
    ¬ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ n : ℕ, 1 ≤ n → ∀ w ∈ bulk γ₀ n, ∀ z ∈ ball w ((1 - ‖w‖ ^ 2) / 2),
      1 / (4 * (1 - ‖w‖ ^ 2)) ≤ ‖normKernelN n z w‖ ∧
        ‖normKernelN n z w‖ ≤ 9 / (4 * (1 - ‖w‖ ^ 2)) := by
  sorry

/-- **Lemma 2.3 (ii)**: near the boundary the normalized kernel is comparable with `n` in discs of
radius `ε / n`. -/
theorem lemma2_3_ii {γ : ℝ} (hγ : 0 < γ) :
    ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧ ∀ n : ℕ, γ < n → ∀ w ∈ annulus γ n, ∀ z ∈ ball w (ε / n),
      n / K ≤ ‖normKernelN n z w‖ ∧ ‖normKernelN n z w‖ ≤ K * n := by
  sorry

end MZPolynomials
