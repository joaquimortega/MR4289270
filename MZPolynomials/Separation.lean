/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.LocalEstimates
public import AnalysisToolkit.Disc.Area
public import AnalysisToolkit.Sequences.Separated
public import MZPolynomials.BergmanKernels

/-!
# Separation and Carleson-type conditions

Section 2.3 of the paper, first part: the pseudohyperbolic distance and separated sets, Lemma 2.6,
and the characterization of the sets with the upper sampling inequality, Proposition 2.4.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-! ### The pseudohyperbolic distance -/

/-- `pseudoDist` is the pseudohyperbolic expression of Tau Ceti. -/
theorem pseudoDist_eq (z w : ℂ) : pseudoDist z w = TauCeti.pseudoHyperbolicExpr z w := by
  sorry

/-- The first inclusion of (16). -/
theorem ball_subset_hypDisc {w : ℂ} (hw : ‖w‖ < 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ball w (ρ / (1 + ρ) * (1 - ‖w‖ ^ 2)) ⊆ hypDisc w ρ := by
  sorry

/-- The second inclusion of (16). It holds for all `ρ < 1`, not only for `ρ < 1/2`. -/
theorem hypDisc_subset_ball {w : ℂ} (hw : ‖w‖ < 1) {ρ : ℝ} (hρ1 : ρ < 1) :
    hypDisc w ρ ⊆ ball w (ρ / (1 - ρ) * (1 - ‖w‖ ^ 2)) := by
  sorry

/-- A set is uniformly discrete if and only if it is `δ`-separated for some `δ ∈ (0, 1]`. -/
theorem isUniformlyDiscrete_iff {Λ : Set ℂ} (hΛ : Λ ⊆ ball 0 1) :
    IsUniformlyDiscrete Λ ↔ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ IsDeltaSeparated δ Λ := by
  sorry

/-- A `δ`-separated set is `δ'`-separated for `δ' ≤ δ`. -/
theorem IsDeltaSeparated.anti {δ δ' : ℝ} {Λ : Set ℂ} (hΛ : Λ ⊆ ball 0 1)
    (h : IsDeltaSeparated δ Λ) (hδ : δ' ≤ δ) : IsDeltaSeparated δ' Λ := by
  sorry

/-- Subsets of `δ`-separated sets are `δ`-separated. -/
theorem IsDeltaSeparated.mono {δ : ℝ} {Λ Λ' : Set ℂ} (h : IsDeltaSeparated δ Λ) (hΛ : Λ' ⊆ Λ) :
    IsDeltaSeparated δ Λ' := by
  sorry

/-- A set with a bounded number of points in the discs `B(w, (1 - |w|)/2)` centred at its points is
a disjoint union of a bounded number of separated sets, with the separation constant `1/5`. This is
the pigeonhole argument of [4, Section 2.11, Lemma 16]. -/
theorem exists_separated_partition {Λ : Set ℂ} (hΛ : Λ ⊆ ball 0 1) {C : ℕ}
    (h : ∀ w ∈ Λ, (Λ ∩ ball w ((1 - ‖w‖) / 2)).encard ≤ C) :
    ∃ Λs : Fin C → Set ℂ, (∀ i, IsDeltaSeparated (1 / 5) (Λs i)) ∧ Λ = ⋃ i, Λs i ∧
      Pairwise fun i j ↦ Disjoint (Λs i) (Λs j) := by
  sorry

/-! ### Lemma 2.6 -/

/-- Inequality (18): the submean value property in the disc `B(a, δ (1 - |a|))`. -/
theorem enorm_sq_div_bergmanKernel_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {a : ℂ} (ha : ‖a‖ < 1) :
    ‖f a‖ₑ ^ 2 / ‖bergmanKernel a a‖ₑ ≤
      ENNReal.ofReal (4 / (Real.pi * δ ^ 2)) * ∫⁻ z in ball a (δ * (1 - ‖a‖)), ‖f z‖ₑ ^ 2 := by
  sorry

/-- **Lemma 2.6** for the points with `|λ| ≥ r`; `r` may be negative. -/
theorem lemma2_6_radius {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {Λ : Set ℂ} (hΛ : Λ ⊆ ball 0 1)
    (h : IsDeltaSeparated δ Λ) (r : ℝ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    sampleSum bergmanKernel (Λ ∩ {z | r ≤ ‖z‖}) f ≤ ENNReal.ofReal (4 / (Real.pi * δ ^ 2)) *
      ∫⁻ z in {z | r - δ * (1 - r) ≤ ‖z‖ ∧ ‖z‖ < 1}, ‖f z‖ₑ ^ 2 := by
  sorry

/-- **Lemma 2.6**: the local Bessel inequality (17), with `γ' = (1 + δ) γ` and `C = 4/(πδ²)`. The
condition `δ ≤ 1` is missing in the paper. -/
theorem lemma2_6 {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {Λ : Set ℂ} (hΛ : Λ ⊆ ball 0 1)
    (h : IsDeltaSeparated δ Λ) (γ : ℝ) (n : ℕ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    sampleSum bergmanKernel (Λ ∩ annulus γ n) f ≤ ENNReal.ofReal (4 / (Real.pi * δ ^ 2)) *
      ∫⁻ z in annulus ((1 + δ) * γ) n, ‖f z‖ₑ ^ 2 := by
  sorry

/-- **Lemma 2.6** for a union of `K` separated sets, with the constant `4K/(πδ²)`. -/
theorem lemma2_6_union {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {K : ℕ} {Λs : Fin K → Set ℂ}
    (hΛ : ∀ i, Λs i ⊆ ball 0 1) (h : ∀ i, IsDeltaSeparated δ (Λs i)) (r : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    sampleSum bergmanKernel ((⋃ i, Λs i) ∩ {z | r ≤ ‖z‖}) f ≤
      ENNReal.ofReal (4 * K / (Real.pi * δ ^ 2)) *
        ∫⁻ z in {z | r - δ * (1 - r) ≤ ‖z‖ ∧ ‖z‖ < 1}, ‖f z‖ₑ ^ 2 := by
  sorry

/-- The Bessel inequality for a union of `K` separated sets. -/
theorem sampleSum_iUnion_le_bergmanSq {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {K : ℕ}
    {Λs : Fin K → Set ℂ} (hΛ : ∀ i, Λs i ⊆ ball 0 1) (h : ∀ i, IsDeltaSeparated δ (Λs i))
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    sampleSum bergmanKernel (⋃ i, Λs i) f ≤ ENNReal.ofReal (4 * K / δ ^ 2) * bergmanSq f := by
  sorry

/-! ### Proposition 2.4 -/

/-- **Proposition 2.4**: the upper sampling inequality for `A²(𝔻)`, finite unions of uniformly
discrete sets, and the number of points in the hyperbolic discs of one radius or of all radii. -/
theorem proposition2_4 {Λ : Set ℂ} (hΛ : Λ ⊆ ball 0 1) :
    List.TFAE [
      ∃ B : ℝ, ∀ f : ℂ → ℂ, MemBergman f →
        sampleSum bergmanKernel Λ f ≤ ENNReal.ofReal B * bergmanSq f,
      ∃ (N : ℕ) (Λs : Fin N → Set ℂ), (∀ i, IsUniformlyDiscrete (Λs i)) ∧ Λ = ⋃ i, Λs i,
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ M : ℕ, ∀ w ∈ ball (0 : ℂ) 1, (Λ ∩ hypDisc w ρ).encard ≤ M,
      ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ M : ℕ, ∀ w ∈ ball (0 : ℂ) 1, (Λ ∩ hypDisc w ρ).encard ≤ M] := by
  sorry

end MZPolynomials
