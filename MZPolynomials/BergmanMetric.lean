/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZPolynomials.CarlesonSequences

/-!
# The first Bergman metric

The Remark after Theorem 2.10: the geometric conditions in terms of the discs `Dₙ(z, r)` of the
metric `kₙ(z, z) ds²`.

Since `√kₙ(z, z)` is comparable with `1/ω(z)`, `ω = polyScale n`, the disc `Dₙ(z, r)` is comparable
with the disc `B(z, c ω(z))`: one inclusion is a logarithmic estimate along curves, the other uses
segments. The two characterizations then follow from those of `CarlesonSequences.lean`.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- The density of the metric is comparable with the inverse of the natural scale. -/
theorem exists_sqrt_kernel_comparable :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ n : ℕ, 1 ≤ n → ∀ z ∈ ball (0 : ℂ) 1,
      a / polyScale n z ≤ √‖bergmanKernelN n z z‖ ∧
        √‖bergmanKernelN n z z‖ ≤ b / polyScale n z := by
  have he2 : Real.exp (-2) ≤ 1 / 4 := by
    have h1 := Real.add_one_le_exp 1
    have h2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h2
  have he0 := Real.exp_pos (-2)
  have ha2 : (Real.exp (-2) / 2) ^ 2 ≤ (1 - Real.exp (-2) * 3) / 4 := by nlinarith
  have ha1 : (Real.exp (-2) / 2) ^ 2 ≤ 1 := by nlinarith
  have he4 : (Real.exp (-2) / 2) ^ 2 = Real.exp (-4) / 4 / 1 := by
    rw [div_pow, ← Real.exp_natCast_mul]; norm_num
  refine ⟨Real.exp (-2) / 2, √3, by positivity, by positivity, fun n hn z hz ↦ ?_⟩
  rw [mem_ball_zero_iff] at hz
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hω := polyScale_pos hn z
  have hd : 0 < 1 - ‖z‖ := by linarith
  have hd2 : 1 - ‖z‖ ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hd3 : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith [norm_nonneg z]
  have hdd : 0 < 1 - ‖z‖ ^ 2 := by linarith
  set k := ‖bergmanKernelN n z z‖ with hk
  have hk0 : 0 ≤ k := norm_nonneg _
  constructor
  · rw [Real.le_sqrt (by positivity) hk0, div_pow, div_le_iff₀ (by positivity)]
    rcases le_or_gt (1 / (n : ℝ)) (1 - ‖z‖) with hl | hl
    · have hω1 : polyScale n z = 1 - ‖z‖ := max_eq_right hl
      have h := lemma2_2_i (γ := 1) one_pos hn (z := z) (by linarith)
      rw [h.2.2, ← hk, mul_one, show (1 : ℝ) + 2 = 3 by norm_num, mul_one_div,
        div_le_iff₀ (by positivity)] at h
      have h1 : (1 - ‖z‖ ^ 2) ^ 2 ≤ 4 * (1 - ‖z‖) ^ 2 :=
        (pow_le_pow_left₀ hdd.le hd3 2).trans_eq (by ring)
      have h2 := h.1.trans (mul_le_mul_of_nonneg_left h1 hk0)
      rw [hω1]
      linarith
    · have hω1 : polyScale n z = 1 / n := max_eq_left hl.le
      rw [hω1]
      rcases eq_or_lt_of_le hn with h1 | h1
      · subst h1
        simp only [Nat.cast_one, div_one, one_pow, mul_one]
        exact ha1.trans (one_le_norm_bergmanKernelN_self 1 z)
      · have h := lemma2_2_ii_lower (γ := 1) one_pos (n := n) (by exact_mod_cast h1) (z := z)
          ⟨by linarith, hz⟩
        rw [mul_one, ← hk] at h
        refine he4.le.trans ?_
        rw [div_one, one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact h
  · rw [Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt (by norm_num),
      le_div_iff₀ (by positivity)]
    rcases le_total (1 / (n : ℝ)) (1 - ‖z‖) with hl | hl
    · rw [show polyScale n z = 1 - ‖z‖ from max_eq_right hl]
      have h1 := norm_bergmanKernelN_self_le_bergmanKernel n hz
      rw [norm_bergmanKernel_self, ← hk, le_div_iff₀ (by positivity)] at h1
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hd2 2) hk0
      linarith
    · rw [show polyScale n z = 1 / n from max_eq_left hl, one_div, inv_pow, ← div_eq_mul_inv,
        div_le_iff₀ (by positivity)]
      have h1 := norm_bergmanKernelN_self_le n hz.le
      rw [← hk] at h1
      nlinarith

/-- The logarithmic estimate of the metric: the Euclidean length of a curve of small length for
the metric is controlled by the scale at its initial point. -/
private lemma norm_sub_le_of_bergmanLength_lt {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {n : ℕ}
    (hn : 1 ≤ n) (hk : ∀ z ∈ ball (0 : ℂ) 1, a / polyScale n z ≤ √‖bergmanKernelN n z z‖)
    {c : ℝ → ℂ} (hc : ContDiffOn ℝ 1 c (Icc 0 1)) (hm : MapsTo c (Icc 0 1) (ball 0 1))
    (hl : bergmanLength n c < ENNReal.ofReal r) :
    ‖c 1 - c 0‖ ≤ (Real.exp (r / a) - 1) * polyScale n (c 0) := by
  set v : ℝ → ℝ := fun t ↦ ‖derivWithin c (Icc 0 1) t‖ with hv
  have hdc : ContinuousOn (derivWithin c (Icc 0 1)) (Icc 0 1) :=
    hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hvc : ContinuousOn v (Icc 0 1) := hdc.norm
  set ω := polyScale n (c 0)
  have hω0 : 0 < ω := polyScale_pos hn _
  set ℓ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, v s
  have huIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hℓc : ContinuousOn ℓ (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval
      (μ := volume) (huIcc.symm ▸ hvc.integrableOn_Icc)
    rwa [huIcc] at this
  have hℓ0 : ℓ 0 = 0 := intervalIntegral.integral_same
  have hℓnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ t := fun t ht ↦
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
  have hint : ∀ t ∈ Icc (0 : ℝ) 1, IntervalIntegrable v volume 0 t := fun t ht ↦
    (hvc.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hℓd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt ℓ (v t) t := fun t ht ↦
    intervalIntegral.integral_hasDerivAt_right (hint t (Ioo_subset_Icc_self ht))
      ((hvc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hvc.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hdist : ∀ t ∈ Icc (0 : ℝ) 1, ‖c t - c 0‖ ≤ ℓ t := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2
    have h1 : ∫ s in (0 : ℝ)..t, derivWithin c (Icc 0 1) s = c t - c 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hc.continuousOn.mono hsub) (fun s hs ↦ ?_)
        ((hdc.mono (uIcc_of_le ht.1 ▸ hsub)).intervalIntegrable)
      have hs1 : s < 1 := hs.2.trans_le ht.2
      have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs.1 hs1
      exact ((hc.differentiableOn one_ne_zero s ⟨hs.1.le, hs1.le⟩).hasDerivWithinAt).hasDerivAt hmem
    rw [← h1]
    exact intervalIntegral.norm_integral_le_integral_norm ht.1
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ω + ℓ t := fun t ht ↦ by linarith [hℓnn t ht]
  set G : ℝ → ℝ := fun t ↦ a * (v t / (ω + ℓ t)) with hG
  have hGc : ContinuousOn G (Icc 0 1) :=
    continuousOn_const.mul (hvc.div (continuousOn_const.add hℓc) fun t ht ↦ (hpos t ht).ne')
  have hG0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ G t := fun t ht ↦
    mul_nonneg ha.le (div_nonneg (norm_nonneg _) (hpos t ht).le)
  have hFTC : ∫ t in (0 : ℝ)..1, G t = a * Real.log (ω + ℓ 1) - a * Real.log (ω + ℓ 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun t ↦ a * Real.log (ω + ℓ t)) zero_le_one
      (continuousOn_const.mul ((continuousOn_const.add hℓc).log fun t ht ↦ (hpos t ht).ne'))
      (fun t ht ↦ ?_) ((huIcc.symm ▸ hGc).intervalIntegrable)
    exact (((hℓd t ht).const_add ω).log (hpos t (Ioo_subset_Icc_self ht)).ne').const_mul a
  have hle : ENNReal.ofReal (∫ t in (0 : ℝ)..1, G t) ≤ bergmanLength n c := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hGc.integrableOn_Icc
        (ae_restrict_of_forall_mem measurableSet_Icc hG0)]
    refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
    have h1 : polyScale n (c t) ≤ ω + ℓ t := by
      linarith [polyScale_le_add_norm_sub n (c t) (c 0), hdist t ht]
    have h3 : a / (ω + ℓ t) ≤ √‖bergmanKernelN n (c t) (c t)‖ :=
      (div_le_div_of_nonneg_left ha.le (polyScale_pos hn _) h1).trans (hk _ (hm ht))
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    simp only [hG, hv]
    ring
  have h4 := (ENNReal.ofReal_lt_ofReal_iff hr).1 (hle.trans_lt hl)
  rw [hFTC, hℓ0, add_zero, ← mul_sub,
    ← Real.log_div (hpos 1 (right_mem_Icc.2 zero_le_one)).ne' hω0.ne', mul_comm,
    ← lt_div_iff₀ ha, Real.log_lt_iff_lt_exp
      (div_pos (hpos 1 (right_mem_Icc.2 zero_le_one)) hω0), div_lt_iff₀ hω0] at h4
  have h5 := hdist 1 (right_mem_Icc.2 zero_le_one)
  linarith

/-- Every disc of the metric is contained in a Euclidean disc of comparable size. -/
theorem exists_bergmanDisc_subset :
    ∃ a : ℝ, 0 < a ∧ ∀ r : ℝ, 0 < r → ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ,
      bergmanDisc n z r ⊆ closedBall z ((Real.exp (r / a) - 1) * polyScale n z) ∩ ball 0 1 := by
  obtain ⟨a, b, ha, -, hk⟩ := exists_sqrt_kernel_comparable
  refine ⟨a, ha, fun r hr n hn z w hw ↦ ?_⟩
  obtain ⟨c, hc, hm, h0, h1, hl⟩ := hw
  have h := norm_sub_le_of_bergmanLength_lt ha hr hn (fun z hz ↦ (hk n hn z hz).1) hc hm hl
  rw [h0, h1] at h
  refine ⟨by rwa [mem_closedBall, dist_eq_norm], ?_⟩
  exact h1 ▸ hm (right_mem_Icc.2 zero_le_one)

/-- Every disc of the metric contains the part in the unit disc of a Euclidean disc of comparable
size. -/
theorem exists_subset_bergmanDisc {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ z ∈ ball (0 : ℂ) 1,
      ball z (c * polyScale n z) ∩ ball 0 1 ⊆ bergmanDisc n z r := by
  obtain ⟨a, b, -, hb, hk⟩ := exists_sqrt_kernel_comparable
  set c₀ := min (1 / 2) (r / (4 * b))
  have hc₀ : 0 < c₀ := lt_min (by norm_num) (by positivity)
  refine ⟨c₀, hc₀, fun n hn z hz w hw ↦ ?_⟩
  obtain ⟨hw, hw1⟩ := hw
  rw [mem_ball, dist_eq_norm] at hw
  have hω := polyScale_pos hn z
  set γ : ℝ → ℂ := fun t ↦ z + (t : ℂ) * (w - z) with hγ
  have hγd : ∀ t, HasDerivAt γ (w - z) t := fun t ↦ by
    refine HasDerivAt.const_add z ?_
    simpa using ((hasDerivAt_id t).ofReal_comp).mul_const (w - z)
  have hγc : ContDiff ℝ 1 γ :=
    contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hm : MapsTo γ (Icc 0 1) (ball 0 1) := fun t ht ↦ by
    have := (convex_ball (0 : ℂ) 1).add_smul_sub_mem hz hw1 ht
    rwa [Complex.real_smul] at this
  refine ⟨γ, hγc.contDiffOn, hm, by simp [hγ], by simp [hγ], ?_⟩
  set M := 2 * b / polyScale n z * ‖w - z‖
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ENNReal.ofReal √‖bergmanKernelN n (γ t) (γ t)‖ * ‖derivWithin γ (Icc 0 1) t‖ₑ ≤
        ENNReal.ofReal M := by
    intro t ht
    rw [(hγd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht), ← ofReal_norm,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hdist : ‖γ t - z‖ ≤ 1 / 2 * polyScale n z := by
      have h1 : ‖γ t - z‖ = t * ‖w - z‖ := by
        rw [hγ]
        simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      rw [h1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
        (hw.le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hω.le))
    have h2 : polyScale n z / 2 ≤ polyScale n (γ t) := by
      have h3 := polyScale_le_add_norm_sub n z (γ t)
      rw [norm_sub_rev] at h3
      linarith
    refine (hk n hn _ (hm ht)).2.trans ?_
    refine (div_le_div_of_nonneg_left hb.le (by positivity) h2).trans_eq ?_
    field_simp
  have hlen : bergmanLength n γ ≤ ENNReal.ofReal M := by
    refine (setLIntegral_mono' measurableSet_Icc hbound).trans_eq ?_
    simp
  refine hlen.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).2 ?_)
  have h1 : M ≤ 2 * b / polyScale n z * (r / (4 * b) * polyScale n z) :=
    mul_le_mul_of_nonneg_left (hw.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hω.le))
      (by positivity)
  have h2 : 2 * b / polyScale n z * (r / (4 * b) * polyScale n z) = r / 2 := by
    field_simp
    ring
  linarith

/-- For every factor `c₀` there is a radius `r` such that the discs `Dₙ(z, r)` of the metric are
contained in the discs `B(z, c₀ ω(z))`, where `ω = polyScale n`. -/
private lemma exists_bergmanDisc_subset_ball {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ,
      bergmanDisc n z r ⊆ ball z (c₀ * polyScale n z) ∩ ball 0 1 := by
  obtain ⟨a, ha, hsub⟩ := exists_bergmanDisc_subset
  set r := a * Real.log (1 + c₀ / 2) with hrdef
  have hr : 0 < r := mul_pos ha (Real.log_pos (by linarith))
  have hexp : Real.exp (r / a) - 1 = c₀ / 2 := by
    rw [hrdef, mul_div_cancel_left₀ _ ha.ne', Real.exp_log (by positivity)]
    ring
  refine ⟨r, hr, fun n hn z ↦ (hsub r hr n hn z).trans (inter_subset_inter_left _ ?_)⟩
  refine closedBall_subset_ball ?_
  rw [hexp]
  exact mul_lt_mul_of_pos_right (half_lt_self hc₀) (polyScale_pos hn z)

/-- The area of the part in the unit disc of a disc centred at a point of the unit disc. -/
private lemma le_volume_ball_inter_unitBall {z : ℂ} (hz : ‖z‖ < 1) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) :
    ENNReal.ofReal (Real.pi * s ^ 2 / 4) ≤ volume (ball z s ∩ ball 0 1) := by
  have hvol : ∀ u : ℂ, volume (ball u (s / 2)) = ENNReal.ofReal (Real.pi * s ^ 2 / 4) := by
    intro u
    rw [Complex.volume_ball, ← NNReal.coe_real_pi,
      show (NNReal.pi : ℝ) * s ^ 2 / 4 = (s / 2) ^ 2 * NNReal.pi by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_coe_nnreal]
  obtain ⟨u, hu⟩ : ∃ u : ℂ, ball u (s / 2) ⊆ ball z s ∩ ball 0 1 := by
    rcases le_or_gt ‖z‖ (s / 2) with h | h
    · refine ⟨0, subset_inter (ball_subset_ball' ?_) (ball_subset_ball (by linarith))⟩
      rw [dist_zero_left]
      linarith
    · have hz0 : 0 < ‖z‖ := (half_pos hs).trans h
      set t := s / (2 * ‖z‖) with ht
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      have htz : t * ‖z‖ = s / 2 := by rw [ht]; field_simp
      set u : ℂ := ((1 - t : ℝ) : ℂ) * z with hu
      have hun : ‖u‖ = ‖z‖ - s / 2 := by
        rw [hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), sub_mul, one_mul,
          htz]
      have huz : dist u z = s / 2 := by
        have : u - z = -((t : ℂ) * z) := by rw [hu]; push_cast; ring
        rw [dist_eq_norm, this, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0,
          htz]
      refine ⟨u, subset_inter (ball_subset_ball' (by linarith)) (ball_subset_ball' ?_)⟩
      rw [dist_zero_right]
      linarith
  exact (hvol u).symm.le.trans (measure_mono hu)

/-- The area of the discs of the metric is at least a multiple of the square of the scale. -/
private lemma exists_le_volume_bergmanDisc {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ z ∈ ball (0 : ℂ) 1,
      ENNReal.ofReal (c * polyScale n z ^ 2) ≤ volume (bergmanDisc n z r) := by
  obtain ⟨c, hc, h⟩ := exists_subset_bergmanDisc hr
  set c₁ := min c 1
  have hc₁0 : 0 < c₁ := lt_min hc one_pos
  refine ⟨Real.pi * c₁ ^ 2 / 4, by positivity, fun n hn z hz ↦ ?_⟩
  have hω := polyScale_pos hn z
  have hω1 : polyScale n z ≤ 1 := by
    refine max_le ?_ (by linarith [norm_nonneg z])
    exact (div_le_one (by exact_mod_cast hn)).2 (by exact_mod_cast hn)
  have h1 := le_volume_ball_inter_unitBall (mem_ball_zero_iff.1 hz) (mul_pos hc₁0 hω)
    ((mul_le_mul (min_le_right _ _) hω1 hω.le zero_le_one).trans_eq (one_mul 1))
  rw [show Real.pi * c₁ ^ 2 / 4 * polyScale n z ^ 2 = Real.pi * (c₁ * polyScale n z) ^ 2 / 4 by
    ring]
  refine h1.trans (measure_mono (Subset.trans ?_ (h n hn z hz)))
  exact inter_subset_inter_left _ (ball_subset_ball
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hω.le))

/-- **Remark after Theorem 2.10**: `(μₙ)` is a Carleson sequence if and only if
`μₙ(Dₙ(z, r)) ≤ C |Dₙ(z, r)|` for some `r > 0`. -/
theorem isCarlesonSeq_iff_bergmanDisc (μ : ℕ → Measure ℂ) :
    IsCarlesonSeq μ ↔ ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0, ∀ n : ℕ, 1 ≤ n → ∀ z ∈ ball (0 : ℂ) 1,
      μ n (bergmanDisc n z r) ≤ C * volume (bergmanDisc n z r) := by
  obtain ⟨a, ha, hsub⟩ := exists_bergmanDisc_subset
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨c₀, hc₀, K, hnec⟩ := exists_polyScale_of_carleson
    obtain ⟨r, hr, hin⟩ := exists_bergmanDisc_subset_ball hc₀
    obtain ⟨v, hv, hvol⟩ := exists_le_volume_bergmanDisc hr
    refine ⟨r, hr, K * C * v⁻¹.toNNReal, fun n hn z hz ↦ ?_⟩
    have := polyScale_pos hn z
    refine (measure_mono (hin n hn z)).trans ((hnec C n hn (μ n) (hC n hn) z hz).trans ?_)
    have h2 : ENNReal.ofReal (polyScale n z ^ 2) ≤
        (v⁻¹.toNNReal : ℝ≥0∞) * volume (bergmanDisc n z r) := by
      refine le_trans ?_ (mul_le_mul_right (hvol n hn z hz) _)
      rw [show (v⁻¹.toNNReal : ℝ≥0∞) = ENNReal.ofReal v⁻¹ from rfl,
        ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_left₀ hv.ne']
    refine (mul_le_mul_right h2 _).trans_eq ?_
    push_cast
    ring
  · rintro ⟨r, hr, C, h⟩
    obtain ⟨c, hc, hin⟩ := exists_subset_bergmanDisc hr
    obtain ⟨K, hsuf⟩ := exists_carleson_of_polyScale hc
    set R := Real.exp (r / a) - 1 with hR
    have hR0 : 0 ≤ R := by
      have := Real.one_le_exp (show 0 ≤ r / a by positivity)
      linarith
    set D : ℝ≥0 := C * (R ^ 2 * Real.pi).toNNReal with hD
    refine ⟨K * D, fun n hn p hp ↦ ?_⟩
    have key := hsuf D n hn (μ n) (fun z hz ↦ ?_) p hp
    · exact_mod_cast key
    have hω := polyScale_pos hn z
    refine (measure_mono (hin n hn z hz)).trans ((h n hn z hz).trans ?_)
    have h1 : volume (bergmanDisc n z r) ≤
        ((R ^ 2 * Real.pi).toNNReal : ℝ≥0∞) * ENNReal.ofReal (polyScale n z ^ 2) := by
      refine (measure_mono ((hsub r hr n hn z).trans inter_subset_left)).trans_eq ?_
      rw [Complex.volume_closedBall, ← hR,
        show ((R ^ 2 * Real.pi).toNNReal : ℝ≥0∞) = ENNReal.ofReal (R ^ 2 * Real.pi) from rfl,
        ← ENNReal.ofReal_pow (mul_nonneg hR0 hω.le),
        show (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi by
          rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal],
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    refine (mul_le_mul_right h1 _).trans_eq ?_
    rw [hD, ENNReal.coe_mul, mul_assoc]

/-- The mass on a measurable set of a sum of point masses with weights. -/
private lemma sum_smul_dirac_apply (Λ : Set ℂ) (f : ℂ → ℝ≥0∞) {s : Set ℂ} (hs : MeasurableSet s) :
    (Measure.sum fun a : Λ ↦ f a • Measure.dirac (a : ℂ)) s = ∑' a : (Λ ∩ s : Set ℂ), f a := by
  rw [Measure.sum_apply _ hs, tsum_subtype (Λ ∩ s) f, ← indicator_indicator, ← tsum_subtype]
  refine tsum_congr fun a ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases h : (a : ℂ) ∈ s <;> simp [h]

/-- The upper inequality bounds the number of points in the discs of the metric, one degree at a
time. -/
private lemma exists_encard_bergmanDisc_le (B : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ Λ : Set ℂ, Λ ⊆ ball 0 1 → UpperMZAt B n Λ →
      ∀ z ∈ ball (0 : ℂ) 1, (Λ ∩ bergmanDisc n z r).encard ≤ C := by
  obtain ⟨a, b, -, hb, hk⟩ := exists_sqrt_kernel_comparable
  obtain ⟨c, hc, K, hnec⟩ := exists_polyScale_of_carleson
  set c₀ := min c (1 / 2)
  have hc₀ : 0 < c₀ := lt_min hc (by norm_num)
  obtain ⟨r, hr, hsub⟩ := exists_bergmanDisc_subset_ball hc₀
  set C₀ : ℝ≥0 := K * (B / Real.pi).toNNReal with hC₀
  refine ⟨r, hr, ⌈(C₀ : ℝ) * (4 * b ^ 2)⌉₊, fun n hn Λ hΛ hU z hz ↦ ?_⟩
  set f : ℂ → ℝ≥0∞ := fun w ↦ ‖bergmanKernelN n w w‖ₑ⁻¹ with hf
  set μ : Measure ℂ := Measure.sum fun a : Λ ↦ f a • Measure.dirac (a : ℂ) with hμ
  have hω := polyScale_pos hn z
  set S := Λ ∩ (ball z (c₀ * polyScale n z) ∩ ball 0 1)
  have h1 : Λ ∩ bergmanDisc n z r ⊆ S := inter_subset_inter_right _ (hsub n hn z)
  have h2 : ∑' w : S, f w ≤ C₀ * ENNReal.ofReal (polyScale n z ^ 2) := by
    rw [← sum_smul_dirac_apply Λ f (measurableSet_ball.inter measurableSet_ball), ← hμ]
    have hcar := (upperMZAt_iff_carleson B n hΛ).1 hU
    refine (measure_mono (inter_subset_inter_left _ (ball_subset_ball
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hω.le)))).trans ?_
    have := hnec (B / Real.pi).toNNReal n hn μ hcar z hz
    rwa [hC₀, ENNReal.coe_mul]
  set m := ENNReal.ofReal (polyScale n z ^ 2 / (4 * b ^ 2)) with hm
  have h3 : ∀ w ∈ S, m ≤ f w := by
    intro w hw
    have hw1 : w ∈ ball (0 : ℂ) 1 := hw.2.2
    have hωw : polyScale n z / 2 ≤ polyScale n w := by
      have h4 := polyScale_le_add_norm_sub n z w
      have h5 : ‖z - w‖ ≤ 1 / 2 * polyScale n z := by
        rw [norm_sub_rev, ← dist_eq_norm]
        exact (le_of_lt hw.2.1).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hω.le)
      linarith
    have hk1 := norm_bergmanKernelN_self_pos n w
    have h6 : √‖bergmanKernelN n w w‖ ≤ 2 * b / polyScale n z := by
      refine (hk n hn w hw1).2.trans ?_
      refine (div_le_div_of_nonneg_left hb.le (by positivity) hωw).trans_eq ?_
      field_simp
    rw [Real.sqrt_le_left (by positivity)] at h6
    simp only [hm, hf]
    rw [← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hk1]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show polyScale n z ^ 2 / (4 * b ^ 2) = ((2 * b / polyScale n z) ^ 2)⁻¹ by
      field_simp; ring]
    exact inv_anti₀ hk1 h6
  have h7 : m * (S.encard : ℝ≥0∞) ≤ C₀ * ENNReal.ofReal (polyScale n z ^ 2) := by
    rw [mul_comm, ← ENNReal.tsum_set_const]
    exact (tsum_le_tsum fun w : S ↦ h3 w w.property).trans h2
  have h8 : (S.encard : ℝ≥0∞) ≤ (⌈(C₀ : ℝ) * (4 * b ^ 2)⌉₊ : ℝ≥0∞) := by
    have hm0 : m ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    rw [← ENNReal.mul_le_mul_iff_right hm0 ENNReal.ofReal_ne_top]
    refine h7.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal, hm,
      ← ENNReal.ofReal_mul C₀.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))
    field_simp
  refine (encard_le_encard h1).trans ?_
  exact_mod_cast h8

/-- A bound on the number of points in the discs of the metric gives the upper inequality, one
degree at a time. -/
private lemma exists_upperMZAt_of_encard_bergmanDisc_le {r : ℝ} (hr : 0 < r) (C : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ Λ : Set ℂ, Λ ⊆ ball 0 1 →
      (∀ z ∈ ball (0 : ℂ) 1, (Λ ∩ bergmanDisc n z r).encard ≤ C) → UpperMZAt B n Λ := by
  obtain ⟨a, b, ha, -, hk⟩ := exists_sqrt_kernel_comparable
  obtain ⟨c, hc, hin⟩ := exists_subset_bergmanDisc hr
  set c₁ := min c 1
  have hc₁ : 0 < c₁ := lt_min hc one_pos
  obtain ⟨K, hsuf⟩ := exists_carleson_of_polyScale hc₁
  set C₁ : ℝ≥0 := (4 * C / a ^ 2).toNNReal
  refine ⟨(K * C₁ : ℝ≥0) * Real.pi + 1, by positivity, fun n hn Λ hΛ h ↦ ?_⟩
  set f : ℂ → ℝ≥0∞ := fun w ↦ ‖bergmanKernelN n w w‖ₑ⁻¹ with hf
  set μ : Measure ℂ := Measure.sum fun a : Λ ↦ f a • Measure.dirac (a : ℂ) with hμ
  have hμb : ∀ z ∈ ball (0 : ℂ) 1,
      μ (ball z (c₁ * polyScale n z) ∩ ball 0 1) ≤ C₁ * ENNReal.ofReal (polyScale n z ^ 2) := by
    intro z hz
    have hω := polyScale_pos hn z
    set S := Λ ∩ (ball z (c₁ * polyScale n z) ∩ ball 0 1) with hS
    set M := ENNReal.ofReal (4 * polyScale n z ^ 2 / a ^ 2) with hM
    have h3 : ∀ w ∈ S, f w ≤ M := by
      intro w hw
      have hw1 : w ∈ ball (0 : ℂ) 1 := hw.2.2
      have hωw := polyScale_pos hn w
      have hωw2 : polyScale n w ≤ 2 * polyScale n z := by
        have h4 := polyScale_le_add_norm_sub n w z
        have h5 : ‖w - z‖ ≤ 1 * polyScale n z := by
          rw [← dist_eq_norm]
          exact (le_of_lt hw.2.1).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hω.le)
        linarith
      have hk1 := norm_bergmanKernelN_self_pos n w
      have h6 : a / (2 * polyScale n z) ≤ √‖bergmanKernelN n w w‖ :=
        (div_le_div_of_nonneg_left ha.le hωw hωw2).trans (hk n hn w hw1).1
      rw [Real.le_sqrt (by positivity) hk1.le] at h6
      simp only [hM, hf]
      rw [← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hk1]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show 4 * polyScale n z ^ 2 / a ^ 2 = ((a / (2 * polyScale n z)) ^ 2)⁻¹ by
        field_simp; ring]
      exact inv_anti₀ (by positivity) h6
    have hcard : S.encard ≤ C := by
      refine (encard_le_encard (inter_subset_inter_right _ ?_)).trans (h z hz)
      exact (inter_subset_inter_left _ (ball_subset_ball
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hω.le))).trans (hin n hn z hz)
    rw [hμ, sum_smul_dirac_apply Λ f (measurableSet_ball.inter measurableSet_ball), ← hS]
    refine (tsum_le_tsum fun w : S ↦ h3 w w.property).trans ?_
    rw [ENNReal.tsum_set_const]
    refine (mul_le_mul_left (show (S.encard : ℝ≥0∞) ≤ (C : ℝ≥0∞) by exact_mod_cast hcard) _
      ).trans_eq ?_
    rw [hM, ← ENNReal.ofReal_natCast,
      show (C₁ : ℝ≥0∞) = ENNReal.ofReal (4 * C / a ^ 2) from rfl,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [upperMZAt_iff_carleson _ n hΛ]
  intro p hp
  refine (hsuf C₁ n hn μ hμb p hp).trans (mul_le_mul_left ?_ _)
  rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ Real.pi_pos]
  exact le_add_of_nonneg_right zero_le_one

/-- **Remark after Theorem 2.10**: the conditions of Theorem 2.9 (ii) are equivalent to
`#(Λₙ ∩ Dₙ(z, r)) ≤ C` for some `r > 0`. -/
theorem upperMZ_iff_bergmanDisc {Λ : ℕ → Set ℂ} (hΛ : ∀ n, Λ n ⊆ ball 0 1) :
    (∃ B : ℝ, 0 < B ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, UpperMZAt B n (Λ n)) ↔
      ∃ r : ℝ, 0 < r ∧ ∃ C n₀ : ℕ, ∀ n ≥ n₀, ∀ z ∈ ball (0 : ℂ) 1,
        (Λ n ∩ bergmanDisc n z r).encard ≤ C := by
  constructor
  · rintro ⟨B, -, n₀, h⟩
    obtain ⟨r, hr, C, hC⟩ := exists_encard_bergmanDisc_le B
    exact ⟨r, hr, C, max n₀ 1, fun n hn ↦
      hC n ((le_max_right _ _).trans hn) (Λ n) (hΛ n) (h n ((le_max_left _ _).trans hn))⟩
  · rintro ⟨r, hr, C, n₀, h⟩
    obtain ⟨B, hB, hU⟩ := exists_upperMZAt_of_encard_bergmanDisc_le hr C
    exact ⟨B, hB, max n₀ 1, fun n hn ↦
      hU n ((le_max_right _ _).trans hn) (Λ n) (hΛ n) (h n ((le_max_left _ _).trans hn))⟩

end MZPolynomials
