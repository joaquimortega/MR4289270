/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZPolynomials.SamplingSubset

/-!
# Sampling implies Marcinkiewicz–Zygmund inequalities

Section 2.4 of the paper: Theorem 2.11, which is also Theorem 1.1 (i). The set `Λ` is replaced
by a uniformly discrete sampling set `Λ' ⊆ Λ` (Lemma 2.5): by Lemma 2.6 and Corollary 2.1 the points
of `Λ'` near the circle carry little of the norm of a polynomial, so those of the bulk give the
lower inequality; the upper one follows from Lemma 2.2 (i). See E-06 in `NOTEBOOK.md`.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- A set with the upper sampling inequality for `A²(𝔻)` has finitely many points in `B_{1 - γ/n}`.
-/
private lemma finite_inter_bulk {Λ : Set ℂ} {B : ℝ}
    (hS : ∀ f : ℂ → ℂ, MemBergman f →
      sampleSum bergmanKernel Λ f ≤ ENNReal.ofReal B * bergmanSq f)
    {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) : (Λ ∩ bulk γ n).Finite := by
  set ρ := 1 - γ / n
  rcases le_or_gt ρ 0 with h0 | h0
  · have : bulk γ n = ∅ := eq_empty_of_forall_notMem fun z hz ↦
      (norm_nonneg z).not_gt (lt_of_lt_of_le hz h0)
    simp [this]
  have hρ1 : ρ < 1 := by
    have : 0 < γ / n := div_pos hγ (by exact_mod_cast hn)
    linarith
  have hρ2 : 0 < 1 - ρ ^ 2 := by
    have := pow_lt_one₀ h0.le hρ1 two_ne_zero
    linarith
  have h1 : MemBergman fun _ : ℂ ↦ (1 : ℂ) := by simpa using memBergman_eval 1
  have hsum : sampleSum bergmanKernel (Λ ∩ bulk γ n) (fun _ ↦ 1) < ∞ :=
    ((sampleSum_mono inter_subset_left).trans (hS _ h1)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1.bergmanSq_lt_top)
  have hle := (mul_encard_le_sampleSum (K := bergmanKernel) (Λ := Λ ∩ bulk γ n)
    (f := fun _ ↦ 1) (c := ENNReal.ofReal ((1 - ρ ^ 2) ^ 2)) fun a ha ↦ ?_).trans_lt hsum
  · rw [← encard_lt_top_iff, lt_top_iff_ne_top]
    intro htop
    rw [htop, ENat.toENNReal_top, ENNReal.mul_top (by positivity)] at hle
    exact lt_irrefl _ hle
  have haρ : ‖a‖ < ρ := ha.2
  have ha1 : 0 < 1 - ‖a‖ ^ 2 := by
    have := pow_lt_one₀ (norm_nonneg a) (haρ.trans hρ1) two_ne_zero
    linarith
  have hk : 0 < 1 / (1 - ‖a‖ ^ 2) ^ 2 := by positivity
  rw [← ofReal_norm (bergmanKernel a a), norm_bergmanKernel_self, eNorm_one, one_pow, one_div,
    ← ENNReal.ofReal_inv_of_pos hk, one_div, inv_inv]
  refine ENNReal.ofReal_le_ofReal ?_
  gcongr

/-- **Theorem 2.11**, Theorem 1.1 (i): if `Λ` is a sampling set for `A²(𝔻)`, then for `γ` small
enough the sets `Λ ∩ B_{1 - γ/n}` are a Marcinkiewicz–Zygmund family for `𝒫ₙ`. -/
theorem theorem2_11 {Λ : Set ℂ} (h : IsSamplingBergman Λ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → IsMZBergman fun n ↦ Λ ∩ bulk γ n := by
  obtain ⟨Λ', hsub, hud, hΛ'1, A', B', hA', -, hS'⟩ := lemma2_5 h
  obtain ⟨hΛ1, A, B, -, hB, hS⟩ := h
  obtain ⟨δ, hδ, hδ1, hsep⟩ := (isUniformlyDiscrete_iff hΛ'1).1 hud
  obtain ⟨γ₁, hγ₁, hsmall⟩ := corollary2_1_small (ε := A' * δ ^ 2 / 8) (by positivity)
  refine ⟨γ₁ / 2, half_pos hγ₁, fun γ hγ hγle ↦ ⟨fun n ↦ inter_subset_left.trans hΛ1, ?_⟩⟩
  have hc := kernelConst_pos hγ
  set cγ := 1 - Real.exp (-(2 * γ)) * (1 + 2 * γ)
  refine ⟨A' / 2, cγ⁻¹ * B, half_pos hA', by positivity, 1, fun n hn ↦ ⟨?_, fun p hp ↦ ?_⟩⟩
  · exact finite_inter_bulk (fun f hf ↦ (hS f hf).2) hγ hn
  set f : ℂ → ℂ := fun z ↦ p.eval z
  have hf : MemBergman f := memBergman_eval p
  have hfd : DifferentiableOn ℂ f (ball 0 1) := hf.differentiableOn
  have hbulk : ∀ a ∈ bulk γ n, ‖a‖ ≤ 1 - γ / n := fun a ha ↦ le_of_lt ha
  have hbulk1 : ∀ a ∈ bulk γ n, ‖a‖ < 1 := fun a ha ↦ by
    have : 0 ≤ γ / n := by positivity
    exact lt_of_lt_of_le ha (by linarith)
  constructor
  · have hann : sampleSum bergmanKernel (Λ' ∩ annulus γ n) f ≤
        ENNReal.ofReal (A' / 2) * bergmanSq f := by
      have h1δ : (1 + δ) * γ ≤ γ₁ :=
        (mul_le_mul_of_nonneg_right (by linarith : 1 + δ ≤ 2) hγ.le).trans (by linarith)
      have h2 := hsmall ((1 + δ) * γ) (by positivity) h1δ n p hp
      refine (lemma2_6 hδ hδ1 hΛ'1 hsep γ n hfd).trans ?_
      have h3 : ENNReal.ofReal (4 / (Real.pi * δ ^ 2)) =
          ENNReal.ofReal (4 / δ ^ 2) * (ENNReal.ofReal Real.pi)⁻¹ := by
        rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos Real.pi_pos, div_div, mul_comm Real.pi]
      rw [h3, mul_assoc]
      refine (mul_le_mul_right h2 _).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp
      ring
    have hcover : Λ' ⊆ (Λ' ∩ bulk γ n) ∪ (Λ' ∩ annulus γ n) := fun a ha ↦ by
      rcases lt_or_ge ‖a‖ (1 - γ / n) with h | h
      · exact Or.inl ⟨ha, h⟩
      · exact Or.inr ⟨ha, h, mem_ball_zero_iff.1 (hΛ'1 ha)⟩
    have htot : ENNReal.ofReal A' * bergmanSq f ≤
        sampleSum bergmanKernel (Λ' ∩ bulk γ n) f + ENNReal.ofReal (A' / 2) * bergmanSq f :=
      (hS' f hf).1.trans <| (sampleSum_mono hcover).trans <|
        sampleSum_union_le.trans (add_le_add_right hann _)
    have hhalf : ENNReal.ofReal (A' / 2) * bergmanSq f ≤
        sampleSum bergmanKernel (Λ' ∩ bulk γ n) f := by
      refine (ENNReal.add_le_add_iff_right
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.bergmanSq_lt_top.ne)).1 (le_trans ?_ htot)
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    have hker : sampleSum bergmanKernel (Λ' ∩ bulk γ n) f ≤
        sampleSum (bergmanKernelN n) (Λ' ∩ bulk γ n) f := by
      have := sampleSum_le_mul_of_kernel_le (K := bergmanKernelN n) (K' := bergmanKernel)
        (Λ := Λ' ∩ bulk γ n) (f := f) one_pos fun a ha ↦ by
          rw [one_mul]
          exact norm_bergmanKernelN_self_le_bergmanKernel n (hbulk1 a ha.2)
      simpa using this
    exact hhalf.trans <| hker.trans <| sampleSum_mono (inter_subset_inter_left _ hsub)
  · have h1 := sampleSum_le_mul_of_kernel_le (K := bergmanKernel) (K' := bergmanKernelN n)
      (Λ := Λ ∩ bulk γ n) (f := f) hc fun a ha ↦ (lemma2_2_i hγ hn (hbulk a ha.2)).1
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hc.le), mul_assoc]
    exact mul_le_mul_right ((sampleSum_mono inter_subset_left).trans (hS f hf).2) _

end MZPolynomials
