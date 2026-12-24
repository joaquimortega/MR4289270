/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZPolynomials.Separation

/-!
# The upper Marcinkiewicz–Zygmund inequality in the Bergman space

Section 2.3 of the paper, second part: Proposition 2.7, Corollary 2.8 and Theorem 2.9. The constants
only depend on `γ` and on the upper bound `B`; the statements are for one set `Λ` and one degree
`n`, and the constants do not depend on them.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- **Proposition 2.7 (i)**: the number of points in the annulus `C_{γ/n}` is at most `C n`. -/
theorem proposition2_7_i {γ : ℝ} (hγ : 0 < γ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ Λ : Set ℂ, Λ ⊆ ball 0 1 → UpperMZAt B n Λ →
      (Λ ∩ annulus γ n).Finite ∧ ((Λ ∩ annulus γ n).ncard : ℝ) ≤ C * n := by
  sorry

/-- **Proposition 2.7 (ii)**, with `γ₀ = 3`: the number of points in the discs `B(z, (1 - |z|)/2)`
of the bulk is bounded. -/
theorem proposition2_7_ii (B : ℝ) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ Λ : Set ℂ, Λ ⊆ ball 0 1 → UpperMZAt B n Λ →
      ∀ z ∈ bulk 3 n, (Λ ∩ ball z ((1 - ‖z‖) / 2)).encard ≤ C := by
  sorry

/-- **Proposition 2.7 (ii)**, consequence: the points in the bulk are a disjoint union of a bounded
number of separated sets, with a separation independent of `n`. -/
theorem proposition2_7_ii_partition (B : ℝ) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ Λ : Set ℂ, Λ ⊆ ball 0 1 → UpperMZAt B n Λ →
      ∃ Λs : Fin C → Set ℂ, (∀ i, IsDeltaSeparated (1 / 5) (Λs i)) ∧ Λ ∩ bulk 3 n = ⋃ i, Λs i ∧
        Pairwise fun i j ↦ Disjoint (Λs i) (Λs j) := by
  sorry

/-- **Proposition 2.7 (iii)**: the number of points in the discs of radius `ε / n` near the boundary
is bounded. -/
theorem proposition2_7_iii {γ : ℝ} (hγ : 0 < γ) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ Λ : Set ℂ, Λ ⊆ ball 0 1 → UpperMZAt B n Λ →
      ∀ z ∈ annulus γ n, (Λ ∩ ball z (ε / n)).encard ≤ C := by
  sorry

/-- **Corollary 2.8**: a set with the upper inequality has at most `C n` points. -/
theorem corollary2_8 (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ Λ : Set ℂ, Λ ⊆ ball 0 1 → UpperMZAt B n Λ →
      Λ.Finite ∧ (Λ.ncard : ℝ) ≤ C * n := by
  sorry

/-- A short proof of Corollary 2.8, with an explicit constant: the sum of the upper inequalities for
an orthonormal basis of `𝒫ₙ` gives `#Λ ≤ B dim 𝒫ₙ`. -/
theorem encard_le_mul_of_upperMZAt {B : ℝ} {n : ℕ} {Λ : Set ℂ} (h : UpperMZAt B n Λ) :
    (Λ.encard : ℝ≥0∞) ≤ ENNReal.ofReal B * (n + 1) := by
  sorry

/-- **Theorem 2.9**, (i) ⇒ (ii), for every `γ ≥ 3`, with uniform constants. -/
theorem theorem2_9_necessity {γ : ℝ} (hγ : 3 ≤ γ) (B : ℝ) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ Λ : Set ℂ, Λ ⊆ ball 0 1 → UpperMZAt B n Λ →
      (∀ w ∈ bulk γ n, (Λ ∩ ball w ((1 - ‖w‖) / 2)).encard ≤ C) ∧
        ∀ w ∈ annulus γ n, (Λ ∩ ball w (1 / n)).encard ≤ C := by
  sorry

/-- **Theorem 2.9**, (ii) ⇒ (i), for every `γ > 0`, with uniform constants. -/
theorem theorem2_9_sufficiency {γ : ℝ} (hγ : 0 < γ) (C : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ Λ : Set ℂ, Λ ⊆ ball 0 1 →
      (∀ w ∈ bulk γ n, (Λ ∩ ball w ((1 - ‖w‖) / 2)).encard ≤ C) →
      (∀ w ∈ annulus γ n, (Λ ∩ ball w (1 / n)).encard ≤ C) → UpperMZAt B n Λ := by
  sorry

/-- **Theorem 2.9**: geometric description of the families with the upper Marcinkiewicz–Zygmund
inequality in the Bergman space, (20) and (21). -/
theorem theorem2_9 {Λ : ℕ → Set ℂ} (hΛ : ∀ n, Λ n ⊆ ball 0 1) :
    (∃ B : ℝ, 0 < B ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, UpperMZAt B n (Λ n)) ↔
      ∃ γ : ℝ, 0 < γ ∧ ∃ C n₀ : ℕ, ∀ n ≥ n₀,
        (∀ w ∈ bulk γ n, (Λ n ∩ ball w ((1 - ‖w‖) / 2)).encard ≤ C) ∧
          ∀ w ∈ annulus γ n, (Λ n ∩ ball w (1 / n)).encard ≤ C := by
  sorry

/-- Any `n + 1` points give a sampling inequality for `𝒫ₙ`, with constants that depend on the points
(introduction of the paper). -/
theorem exists_sampling_of_card_lt {n : ℕ} {s : Finset ℂ} (hs : n < s.card) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ p : ℂ[X], p.natDegree ≤ n →
      ENNReal.ofReal A * bergmanSq (fun z ↦ p.eval z) ≤
          sampleSum (bergmanKernelN n) s (fun z ↦ p.eval z) ∧
        sampleSum (bergmanKernelN n) s (fun z ↦ p.eval z) ≤
          ENNReal.ofReal B * bergmanSq fun z ↦ p.eval z := by
  sorry

end MZPolynomials
