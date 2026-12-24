/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZPolynomials.Separation

/-!
# Weak limits of sets

Section 2.5 of the paper, first part: weak convergence of sets and convergence of the sampling sums.
The convergence (25) of the paper is not true as it is printed; it is replaced by two inequalities.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- Weak convergence in terms of the discs centred at `0`. -/
theorem weaklyConverges_iff {Λ : ℕ → Set ℂ} {L : Set ℂ} :
    WeaklyConverges Λ L ↔ ∀ r : ℝ, r < 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∀ a ∈ Λ n ∩ closedBall 0 r, ∃ b ∈ L ∩ ball 0 1, dist a b < ε) ∧
        ∀ b ∈ L ∩ closedBall 0 r, ∃ a ∈ Λ n ∩ ball 0 1, dist a b < ε := by
  sorry

/-- The definition with Mathlib's Hausdorff distance is the one for the function `dist`. -/
theorem weaklyConverges_iff_dist {Λ : ℕ → Set ℂ} {L : Set ℂ} :
    WeaklyConverges Λ L ↔ WeaklyConvergesFor dist Λ L := by
  sorry

/-- The Euclidean and the pseudohyperbolic distances give the same weak convergence. -/
theorem weaklyConverges_iff_pseudoDist {Λ : ℕ → Set ℂ} {L : Set ℂ} :
    WeaklyConverges Λ L ↔ WeaklyConvergesFor pseudoDist Λ L := by
  sorry

/-- A bound for the number of points of `Λₙ` in an open disc passes to the weak limit. (The paper
says it for the closed discs, and this is not true.) -/
theorem WeaklyConverges.encard_inter_ball_le {Λ : ℕ → Set ℂ} {L : Set ℂ}
    (h : WeaklyConverges Λ L) {w : ℂ} {r : ℝ} (hr : closedBall w r ⊆ ball 0 1) {C : ℕ}
    (hC : ∃ᶠ n in atTop, (Λ n ∩ ball w r).encard ≤ C) : (L ∩ ball w r).encard ≤ C := by
  sorry

/-- (25), lower inequality: the sum over a finite part of the limit is at most the lower limit of
the sums over `Λₙ`, in any open set that contains it. -/
theorem WeaklyConverges.le_liminf {Λ : ℕ → Set ℂ} {L : Set ℂ} (h : WeaklyConverges Λ L)
    {U : Set ℂ} (hU : IsOpen U) (hU1 : U ⊆ ball 0 1) {F : ℂ → ℝ≥0∞} (hF : ContinuousOn F U) :
    ∑' a : (L ∩ U : Set ℂ), F a ≤ liminf (fun n ↦ ∑' a : (Λ n ∩ U : Set ℂ), F a) atTop := by
  sorry

/-- (25), upper inequality: if every point of the limit in the compact set `S` attracts at most `K`
points of `Λₙ`, the upper limit of the sums over `Λₙ ∩ S` is at most `K` times the sum over
`L ∩ S`. The set `L` has to be closed in the unit disc: here it is locally finite. -/
theorem WeaklyConverges.limsup_le {Λ : ℕ → Set ℂ} {L : Set ℂ} (h : WeaklyConverges Λ L)
    (hL : ∀ r < 1, (L ∩ closedBall 0 r).Finite) {S : Set ℂ} (hS : IsCompact S)
    (hS1 : S ⊆ ball 0 1) {K : ℕ}
    (hK : ∀ b ∈ L ∩ S, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, (Λ n ∩ ball b ε).encard ≤ K)
    {F : ℂ → ℝ≥0∞} (hF : ContinuousOn F (ball 0 1)) (hF1 : ∀ z ∈ ball (0 : ℂ) 1, F z ≠ ∞) :
    limsup (fun n ↦ ∑' a : (Λ n ∩ S : Set ℂ), F a) atTop ≤ K * ∑' a : (L ∩ S : Set ℂ), F a := by
  sorry

/-- The convergence of the sampling sums for uniformly separated sets, when the limit has no point
in the boundary of the disc `B`. -/
theorem WeaklyConverges.tendsto_sampleSum {Λ : ℕ → Set ℂ} {L : Set ℂ} (h : WeaklyConverges Λ L)
    (hΛ : ∀ n, Λ n ⊆ ball 0 1) {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ n, IsDeltaSeparated δ (Λ n))
    {c : ℂ} {r : ℝ} (hB : closedBall c r ⊆ ball 0 1) (hL : L ∩ sphere c r = ∅) {f : ℂ → ℂ}
    (hf : ContinuousOn f (ball 0 1)) :
    Tendsto (fun n ↦ sampleSum bergmanKernel (Λ n ∩ closedBall c r) f) atTop
      (𝓝 (sampleSum bergmanKernel (L ∩ closedBall c r) f)) := by
  sorry

/-- The convergence of the sampling sums is false, even for sets with one point, if the limit has a
point in the boundary of the disc `B`. -/
theorem tendsto_sampleSum_printed_false :
    ∃ (Λ : ℕ → Set ℂ) (L : Set ℂ), (∀ n, Λ n ⊆ ball 0 1) ∧ (∀ n, (Λ n).Subsingleton) ∧
      WeaklyConverges Λ L ∧ ¬ Tendsto (fun n ↦ sampleSum bergmanKernel
        (Λ n ∩ closedBall 0 (1 / 2)) fun _ ↦ 1) atTop
        (𝓝 (sampleSum bergmanKernel (L ∩ closedBall 0 (1 / 2)) fun _ ↦ 1)) := by
  sorry

/-- (25) is false: there may be no multiplicities `m(λ)` for which the sums converge, although the
limit has no point in the boundary of `B`. (The sum over a subsequence may converge.) -/
theorem eq25_printed_false :
    ∃ (Λ : ℕ → Set ℂ) (L : Set ℂ), (∀ n, Λ n ⊆ ball 0 1) ∧ (∀ n, (Λ n).encard ≤ 2) ∧
      WeaklyConverges Λ L ∧ L ∩ sphere 0 (1 / 2) = ∅ ∧ ¬ ∃ s : ℝ≥0∞,
        Tendsto (fun n ↦ sampleSum bergmanKernel (Λ n ∩ closedBall 0 (1 / 2)) fun _ ↦ 1) atTop
          (𝓝 s) := by
  sorry

end MZPolynomials
