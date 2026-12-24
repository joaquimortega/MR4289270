/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZPolynomials.HardyKernels

/-!
# There are no sampling sets for the Hardy space

The remark of the introduction and of Section 3.2 of the paper (Thomas; Duren and Schuster).
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- A Blaschke factor has norm at most `1` in the closed disc. -/
private lemma norm_blaschkeFactor_le {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖(z - a) / (1 - conj a * z)‖ ≤ 1 := by
  rw [norm_div]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    Complex.sq_norm, Complex.sq_norm]
  have h : Complex.normSq (1 - conj a * z) - Complex.normSq (z - a) =
      (1 - Complex.normSq a) * (1 - Complex.normSq z) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    ring
  have h1 : Complex.normSq a ≤ 1 := by
    rw [← Complex.sq_norm]; exact pow_le_one₀ (norm_nonneg _) ha.le
  have h2 : Complex.normSq z ≤ 1 := by
    rw [← Complex.sq_norm]; exact pow_le_one₀ (norm_nonneg _) hz
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

/-- The denominator of a Blaschke factor does not vanish in the closed disc. -/
private lemma one_sub_conj_mul_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj a * z ≠ 0 := by
  refine sub_ne_zero.2 fun h ↦ ?_
  have h1 : ‖conj a * z‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [norm_nonneg a, norm_nonneg z]
  rw [← h, norm_one] at h1
  exact lt_irrefl _ h1

/-- A Blaschke factor has norm `1` on the unit circle. -/
private lemma norm_blaschkeFactor_eq {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    ‖(z - a) / (1 - conj a * z)‖ = 1 := by
  have h : 1 - conj a * z = z * conj (z - a) := by
    rw [map_sub, mul_sub, Complex.mul_conj', hz, Complex.ofReal_one, one_pow, mul_comm z]
  have h0 : ‖z - a‖ ≠ 0 := by
    refine norm_ne_zero_iff.2 (sub_ne_zero.2 fun h' ↦ ?_)
    rw [← h', hz] at ha
    exact lt_irrefl _ ha
  rw [norm_div, h, norm_mul, RCLike.norm_conj, hz, one_mul, div_self h0]

/-- A finite Blaschke product: norm `1` in `H²(𝔻)`, bounded by `1` in the disc, and zero at the
given points. -/
theorem exists_blaschke (s : Finset ℂ) (hs : ∀ a ∈ s, ‖a‖ < 1) :
    ∃ f : ℂ → ℂ, MemHardy f ∧ hardySq f = 1 ∧ (∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ ≤ 1) ∧
      ∀ a ∈ s, f a = 0 := by
  set f : ℂ → ℂ := fun z ↦ ∏ a ∈ s, (z - a) / (1 - conj a * z) with hf
  have hdiff : DifferentiableOn ℂ f (closedBall 0 1) := by
    refine DifferentiableOn.fun_finsetProd fun a ha ↦ ?_
    refine DifferentiableOn.fun_div (by fun_prop) (by fun_prop) fun z hz ↦ ?_
    exact one_sub_conj_mul_ne_zero (hs a ha) (mem_closedBall_zero_iff.1 hz)
  have hle (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖f z‖ ≤ 1 := by
    rw [hf, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
      fun a ha ↦ norm_blaschkeFactor_le (hs a ha) hz
  have hone (z : ℂ) (hz : ‖z‖ = 1) : ‖f z‖ = 1 := by
    rw [hf, norm_prod]
    exact Finset.prod_eq_one fun a ha ↦ norm_blaschkeFactor_eq (hs a ha) hz
  have hnorm (r θ : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : ‖circleMap 0 r θ‖ = r := by
    rw [norm_circleMap_zero, abs_of_pos hr.1]
  have hsq : hardySq f = 1 := by
    refine le_antisymm (iSup₂_le fun r hr ↦ ENNReal.ofReal_le_one.2 ?_) ?_
    · refine Real.circleAverage_mono_on_of_le_circle ?_ fun z hz ↦ ?_
      · refine ContinuousOn.circleIntegrable hr.1.le ((hdiff.continuousOn.mono ?_).norm.pow 2)
        exact sphere_subset_closedBall.trans (closedBall_subset_closedBall hr.2.le)
      · rw [mem_sphere_zero_iff_norm, abs_of_pos hr.1] at hz
        exact pow_le_one₀ (norm_nonneg _) (hle z (hz ▸ hr.2.le))
    · have hlim : Tendsto (fun r ↦ Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r) (𝓝[<] 1)
          (𝓝 (Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 1)) := by
        simp only [Real.circleAverage_def]
        refine Tendsto.const_smul ?_ _
        have hIoo : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
        have hcont {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
            Continuous fun θ ↦ ‖f (circleMap 0 r θ)‖ ^ 2 := by
          refine (hdiff.continuousOn.comp_continuous (continuous_circleMap 0 r)
            fun θ ↦ ?_).norm.pow 2
          rwa [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0]
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
          (hIoo.mono fun r hr ↦ (hcont hr.1.le hr.2.le).aestronglyMeasurable)
          (hIoo.mono fun r hr ↦ Eventually.of_forall fun θ _ ↦ ?_)
          intervalIntegrable_const (Eventually.of_forall fun θ _ ↦ ?_)
        · rw [norm_pow, norm_norm]
          exact pow_le_one₀ (norm_nonneg _) (hle _ ((hnorm r θ hr).trans_le hr.2.le))
        · have h1 : circleMap 0 1 θ ∈ closedBall (0 : ℂ) 1 := by simp
          have h2 : Tendsto (fun r : ℝ ↦ circleMap 0 r θ) (𝓝[<] 1)
              (𝓝[closedBall 0 1] circleMap 0 1 θ) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, hIoo.mono fun r hr ↦ ?_⟩
            · have : Continuous fun r : ℝ ↦ circleMap 0 r θ := by
                unfold circleMap; fun_prop
              exact (this.tendsto 1).mono_left nhdsWithin_le_nhds
            · rw [mem_closedBall_zero_iff, hnorm r θ hr]; exact hr.2.le
          exact (((hdiff.continuousOn _ h1).tendsto.comp h2).norm).pow 2
      have hav : Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 1 = 1 := by
        rw [Real.circleAverage_congr_sphere (f₂ := fun _ ↦ 1) fun z hz ↦ ?_,
          Real.circleAverage_const]
        rw [abs_one, mem_sphere_zero_iff_norm] at hz
        simp [hone z hz]
      rw [hav] at hlim
      have := ENNReal.tendsto_ofReal hlim
      rw [ENNReal.ofReal_one] at this
      refine le_of_tendsto this ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) 1) ↦
        ENNReal.ofReal (Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r)) r hr
  refine ⟨f, ⟨hdiff.mono ball_subset_closedBall, hsq ▸ ENNReal.one_lt_top⟩, hsq,
    fun z hz ↦ hle z hz.le, fun a ha ↦ Finset.prod_eq_zero ha ?_⟩
  rw [sub_self, zero_div]

/-- **There are no sampling sets for `H²(𝔻)`**. -/
theorem not_isSamplingHardy (Λ : Set ℂ) : ¬ IsSamplingHardy Λ := by
  rintro ⟨hΛ, A, B, hA, -, h⟩
  have hone : hardySq (fun z ↦ (1 : ℂ[X]).eval z) = 1 := by
    rw [hardySq_eval_eq_circleAverage]
    simp [Real.circleAverage_const]
  set w : Λ → ℝ≥0∞ := fun a ↦ 1 / ‖hardyKernel a a‖ₑ with hw
  have hw_top : ∑' a, w a ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) ?_
    have := (h _ (memHardy_eval 1)).2
    rw [hone, mul_one] at this
    simpa [sampleSum, hw] using this
  obtain ⟨s, hs⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero hw_top).eventually_lt_const
    (ENNReal.ofReal_pos.2 hA)).exists
  obtain ⟨f, hf, hfsq, hfle, hfzero⟩ := exists_blaschke (s.map (Function.Embedding.subtype _))
    fun a ha ↦ by
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
      exact mem_ball_zero_iff.1 (hΛ b.property)
  have hlow := (h f hf).1
  rw [hfsq, mul_one] at hlow
  refine absurd (hlow.trans_lt (lt_of_le_of_lt ?_ hs)) (lt_irrefl _)
  have hsupp : Function.support (fun a : Λ ↦ ‖f a‖ₑ ^ 2 / ‖hardyKernel a a‖ₑ) ⊆
      {a | a ∉ s} := by
    intro a ha has
    refine ha ?_
    have : f a = 0 := hfzero _ (Finset.mem_map_of_mem _ has)
    simp [this]
  rw [sampleSum, ← tsum_subtype_eq_of_support_subset hsupp]
  refine tsum_le_tsum fun a ↦ ENNReal.div_le_div_right ?_ _
  refine pow_le_one₀ zero_le ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 (hfle _ (mem_ball_zero_iff.1 (hΛ a.val.property)))

end MZPolynomials
