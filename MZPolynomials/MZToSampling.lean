/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZPolynomials.SamplingToMZ
public import MZPolynomials.UpperMZ
public import MZPolynomials.WeakLimits

/-!
# From Marcinkiewicz–Zygmund inequalities to sampling

Section 2.5 of the paper, second part: Theorem 2.12, and Theorem 1.1.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- **Theorem 2.12**: if `(Λₙ)` is a Marcinkiewicz–Zygmund family for `𝒫ₙ` in `A²(𝔻)`, a weak limit
of a subsequence of `(Λₙ)` is a sampling set for `A²(𝔻)`. -/
theorem theorem2_12 {Λ : ℕ → Set ℂ} (h : IsMZBergman Λ) {φ : ℕ → ℕ} (hφ : StrictMono φ) {L : Set ℂ}
    (hL : L ⊆ ball 0 1) (hw : WeaklyConverges (fun j ↦ Λ (φ j)) L) : IsSamplingBergman L := by
  sorry

/-- **Theorem 1.1**: sampling sets for `A²(𝔻)` give Marcinkiewicz–Zygmund families for the
polynomials, and the weak limits of these families are sampling sets. -/
theorem theorem1_1 :
    (∀ Λ : Set ℂ, IsSamplingBergman Λ → ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        IsMZBergman fun n ↦ Λ ∩ bulk γ n) ∧
      ∀ (Λ : ℕ → Set ℂ) (L : Set ℂ), IsMZBergman Λ → L ⊆ ball 0 1 → WeaklyConverges Λ L →
        IsSamplingBergman L := by
  sorry

end MZPolynomials
