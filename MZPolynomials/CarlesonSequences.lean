/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Sequences.Carleson
public import MZPolynomials.Separation

/-!
# Carleson sequences for polynomials

Theorem 2.10 of the paper, whose proof is omitted there. The natural scale at the point `z` for the
polynomials of degree `n` is `max (1/n) (1 - |z|)`.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- The scale `max (1/n) (1 - |z|)`. -/
@[expose] noncomputable def polyScale (n : ℕ) (z : ℂ) : ℝ := max (1 / n) (1 - ‖z‖)

/-- The scale is positive. -/
theorem polyScale_pos {n : ℕ} (hn : 1 ≤ n) (z : ℂ) : 0 < polyScale n z := by
  have : (0 : ℝ) < 1 / n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  exact this.trans_le (le_max_left _ _)

/-- The scale is a Lipschitz function with constant `1`. -/
theorem abs_polyScale_sub_le (n : ℕ) (z w : ℂ) : |polyScale n z - polyScale n w| ≤ ‖z - w‖ := by
  unfold polyScale
  rw [max_comm (1 / (n : ℝ)), max_comm (1 / (n : ℝ))]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, norm_sub_rev]
  exact abs_norm_sub_norm_le _ _

/-- The scale is at least `1/n`. -/
private lemma one_div_le_polyScale (n : ℕ) (z : ℂ) : 1 / (n : ℝ) ≤ polyScale n z :=
  le_max_left _ _

/-- The integral on a slightly larger disc is controlled by the integral on the unit disc. -/
private lemma setLIntegral_ball_one_add_le {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hp : p.natDegree ≤ n) :
    ∫⁻ w in ball (0 : ℂ) (1 + 1 / n), ‖p.eval w‖ₑ ^ 2 ≤
      ENNReal.ofReal (Real.exp 4) * ∫⁻ w in ball (0 : ℂ) 1, ‖p.eval w‖ₑ ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := setLIntegral_ball_le_pow_mul_bergmanSq hp (ρ := 1 + 1 / n)
    (le_add_of_nonneg_right (by positivity))
  unfold bergmanSq at h
  rw [mul_left_comm] at h
  have hπ0 : (ENNReal.ofReal Real.pi)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  have hπ : (ENNReal.ofReal Real.pi)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 Real.pi_pos).ne'
  rw [ENNReal.mul_le_mul_iff_right hπ0 hπ] at h
  refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have h1 : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / n) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) h1 _).trans ?_
  rw [← Real.exp_natCast_mul, Real.exp_le_exp]
  have h2 : (1 : ℝ) / n ≤ 1 := (div_le_one (by positivity)).2 hn'
  have h3 : ((2 * n + 2 : ℕ) : ℝ) * (1 / n) = 2 + 2 * (1 / n) := by
    have : (n : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  rw [h3]; linarith

/-- If `μ` is bounded on the discs of the natural scale, its mass in the unit disc is finite. -/
private lemma measure_unitBall_lt_top {c : ℝ} (hc : 0 < c) {C : ℝ≥0} {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure ℂ} (h : ∀ z ∈ ball (0 : ℂ) 1,
      μ (ball z (c * polyScale n z) ∩ ball 0 1) ≤ C * ENNReal.ofReal (polyScale n z ^ 2)) :
    μ (ball 0 1) < ∞ := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have htb : TotallyBounded (ball (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).totallyBounded.subset ball_subset_closedBall
  obtain ⟨t, ht, htf, hcov⟩ := finite_approx_of_totallyBounded htb (c * (1 / n)) (by positivity)
  have hsub : ball (0 : ℂ) 1 ⊆ ⋃ y ∈ t, ball y (c * polyScale n y) ∩ ball 0 1 := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
    exact mem_iUnion₂.2 ⟨y, hy, ball_subset_ball
      (mul_le_mul_of_nonneg_left (one_div_le_polyScale n y) hc.le) hxy, hx⟩
  refine (measure_mono hsub).trans_lt (measure_biUnion_lt_top htf fun y hy ↦ ?_)
  exact (h y (ht hy)).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)

/-- The submean value property of a polynomial, in the form used with the Tonelli theorem. -/
private lemma enorm_eval_sq_le_setLIntegral (p : ℂ[X]) (z : ℂ) {s : ℝ} (hs : 0 < s) :
    ‖p.eval z‖ₑ ^ 2 ≤
      (ENNReal.ofReal (Real.pi * s ^ 2))⁻¹ * ∫⁻ w in ball z s, ‖p.eval w‖ₑ ^ 2 := by
  have h := AnalysisToolkit.ofReal_pi_mul_sq_mul_norm_sq_le_setLIntegral_ball
    (g := fun w ↦ p.eval w) (a := z) hs p.differentiable.differentiableOn
  have e : ∀ x : ℂ, ENNReal.ofReal (‖x‖ ^ 2) = ‖x‖ₑ ^ 2 := fun x ↦ by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [ENNReal.ofReal_mul (by positivity), e] at h
  simp only [e] at h
  have h0 : ENNReal.ofReal (Real.pi * s ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl h0)
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h

/-- The bound of the function `G` of the sufficiency proof. -/
private lemma lintegral_indicator_scale_le {c c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀4 : c₀ ≤ 1 / 4)
    (hc₀c : c₀ ≤ c) {C : ℝ≥0} {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℂ}
    (h : ∀ z ∈ ball (0 : ℂ) 1,
      μ (ball z (c * polyScale n z) ∩ ball 0 1) ≤ C * ENNReal.ofReal (polyScale n z ^ 2))
    (w : ℂ) :
    ∫⁻ z in ball (0 : ℂ) 1, {z | dist w z < c₀ / 4 * polyScale n z}.indicator
        (fun z ↦ (ENNReal.ofReal (Real.pi * (c₀ / 4 * polyScale n z) ^ 2))⁻¹) z ∂μ ≤
      C * ENNReal.ofReal ((17 / 15) ^ 2 / (Real.pi * (c₀ / 4) ^ 2)) := by
  set E := {z : ℂ | dist w z < c₀ / 4 * polyScale n z} with hE
  have hEm : MeasurableSet E := by
    refine (isOpen_lt (by fun_prop) ?_).measurableSet
    unfold polyScale; fun_prop
  rw [setLIntegral_indicator hEm]
  rcases (E ∩ ball (0 : ℂ) 1).eq_empty_or_nonempty with he | ⟨z₀, hz₀E, hz₀⟩
  · simp [he]
  have hω₀ := polyScale_pos hn z₀
  have hcomp : ∀ z ∈ E, 15 / 16 * polyScale n z ≤ polyScale n w ∧
      polyScale n w ≤ 17 / 16 * polyScale n z := by
    intro z hz
    have h1 := abs_polyScale_sub_le n z w
    rw [norm_sub_rev, ← dist_eq_norm] at h1
    have h2 : c₀ / 4 * polyScale n z ≤ 1 / 16 * polyScale n z :=
      mul_le_mul_of_nonneg_right (by linarith) (polyScale_pos hn z).le
    have h3 := abs_le.1 (h1.trans ((le_of_lt hz).trans h2))
    constructor <;> linarith [h3.1, h3.2]
  have hratio : ∀ z ∈ E, 15 / 17 * polyScale n z₀ ≤ polyScale n z ∧
      polyScale n z ≤ 17 / 15 * polyScale n z₀ := by
    intro z hz
    have h1 := hcomp z hz
    have h2 := hcomp z₀ hz₀E
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hsub : E ∩ ball (0 : ℂ) 1 ⊆ ball z₀ (c * polyScale n z₀) ∩ ball 0 1 := by
    rintro z ⟨hz, hz1⟩
    refine ⟨?_, hz1⟩
    rw [mem_ball]
    refine (dist_triangle_left z z₀ w).trans_lt ?_
    have h1 : c₀ / 4 * polyScale n z ≤ c₀ / 4 * (17 / 15 * polyScale n z₀) :=
      mul_le_mul_of_nonneg_left (hratio z hz).2 (by positivity)
    have h2 : c₀ * polyScale n z₀ ≤ c * polyScale n z₀ :=
      mul_le_mul_of_nonneg_right hc₀c hω₀.le
    have h3 := mul_pos hc₀ hω₀
    rw [hE] at hz hz₀E
    simp only [mem_ofPred_eq] at hz hz₀E
    linarith
  set M := (17 / 15) ^ 2 / (Real.pi * (c₀ / 4) ^ 2) with hM
  have hbound : ∀ z ∈ E ∩ ball (0 : ℂ) 1,
      (ENNReal.ofReal (Real.pi * (c₀ / 4 * polyScale n z) ^ 2))⁻¹ ≤
        ENNReal.ofReal (M / polyScale n z₀ ^ 2) := by
    intro z hz
    have hω := polyScale_pos hn z
    rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : polyScale n z₀ ≤ 17 / 15 * polyScale n z := by linarith [(hratio z hz.1).1]
    have h2 : polyScale n z₀ ^ 2 ≤ (17 / 15 * polyScale n z) ^ 2 := pow_le_pow_left₀ hω₀.le h1 2
    rw [hM, div_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left h2
      (show (0 : ℝ) ≤ Real.pi * (c₀ / 4) ^ 2 by positivity)
    linear_combination h3
  refine (setLIntegral_mono measurable_const hbound).trans ?_
  rw [setLIntegral_const]
  refine (mul_le_mul_right ((measure_mono hsub).trans (h z₀ hz₀)) _).trans ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity)]

/-- Sufficiency at the natural scale: a bound `μ(B(z, c ω(z))) ≤ C ω(z)²`, `ω = polyScale n`, gives
the Carleson inequality for `𝒫ₙ`. -/
theorem exists_carleson_of_polyScale {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ≥0, ∀ (C : ℝ≥0) (n : ℕ), 1 ≤ n → ∀ μ : Measure ℂ,
      (∀ z ∈ ball (0 : ℂ) 1,
        μ (ball z (c * polyScale n z) ∩ ball 0 1) ≤ C * ENNReal.ofReal (polyScale n z ^ 2)) →
      ∀ p : ℂ[X], p.natDegree ≤ n →
        ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ^ 2 ∂μ ≤
          K * C * ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ^ 2 := by
  set c₀ := min c (1 / 4)
  have hc₀ : 0 < c₀ := lt_min hc (by norm_num)
  set M := (17 / 15) ^ 2 / (Real.pi * (c₀ / 4) ^ 2)
  refine ⟨(M * Real.exp 4).toNNReal, fun C n hn μ h p hp ↦ ?_⟩
  set ν := μ.restrict (ball (0 : ℂ) 1) with hν
  have : IsFiniteMeasure ν := ⟨by
    rw [hν, Measure.restrict_apply_univ]
    exact measure_unitBall_lt_top hc hn h⟩
  set s : ℂ → ℝ := fun z ↦ c₀ / 4 * polyScale n z with hs
  have hspos : ∀ z, 0 < s z := fun z ↦ mul_pos (by positivity) (polyScale_pos hn z)
  have hscont : Continuous s := by simp only [hs, polyScale]; fun_prop
  set g : ℂ → ℝ≥0∞ := fun z ↦ (ENNReal.ofReal (Real.pi * s z ^ 2))⁻¹
  have hgm : Measurable g := by fun_prop
  set T : Set (ℂ × ℂ) := {q | dist q.2 q.1 < s q.1}
  have hT : MeasurableSet T :=
    (isOpen_lt (by fun_prop) (hscont.comp continuous_fst)).measurableSet
  set F : ℂ → ℂ → ℝ≥0∞ := fun z w ↦ T.indicator (fun q ↦ g q.1 * ‖p.eval q.2‖ₑ ^ 2) (z, w)
  have hFm : Measurable (Function.uncurry F) :=
    Measurable.indicator ((hgm.comp measurable_fst).mul
      (((p.continuous.comp continuous_snd).measurable.eNorm).pow_const 2)) hT
  have h1 : ∀ z, ‖p.eval z‖ₑ ^ 2 ≤ ∫⁻ w, F z w := by
    intro z
    refine (enorm_eval_sq_le_setLIntegral p z (hspos z)).trans_eq ?_
    rw [← lintegral_const_mul _ (p.continuous.measurable.eNorm.pow_const 2),
      ← lintegral_indicator measurableSet_ball]
    rfl
  have h2 : ∀ w, ∫⁻ z, F z w ∂ν =
      (∫⁻ z, {z | dist w z < s z}.indicator g z ∂ν) * ‖p.eval w‖ₑ ^ 2 := by
    intro w
    have hm : MeasurableSet {z | dist w z < s z} :=
      (isOpen_lt (by fun_prop) hscont).measurableSet
    rw [← lintegral_mul_const _ (hgm.indicator hm)]
    refine lintegral_congr fun z ↦ ?_
    exact indicator_mul_left {z | dist w z < s z} g (fun _ ↦ ‖p.eval w‖ₑ ^ 2)
  have h3 : ∀ w, ∫⁻ z, F z w ∂ν ≤
      (ball (0 : ℂ) (1 + 1 / n)).indicator (fun w ↦ C * ENNReal.ofReal M * ‖p.eval w‖ₑ ^ 2) w := by
    intro w
    rw [h2]
    by_cases hw : w ∈ ball (0 : ℂ) (1 + 1 / n)
    · rw [indicator_of_mem hw]
      exact mul_le_mul_left (lintegral_indicator_scale_le hc₀ (min_le_right _ _)
        (min_le_left _ _) hn h w) _
    · have : ∫⁻ z, {z | dist w z < s z}.indicator g z ∂ν = 0 := by
        refine setLIntegral_eq_zero measurableSet_ball fun z hz ↦ indicator_of_notMem ?_ _
        intro (hzw : dist w z < s z)
        rw [mem_ball_zero_iff] at hz hw
        have hs1 : s z ≤ polyScale n z := by
          have : c₀ / 4 ≤ 1 := by linarith [min_le_right c (1 / 4)]
          exact mul_le_of_le_one_left (polyScale_pos hn z).le this
        have h4 : ‖w‖ ≤ ‖z‖ + dist w z := by
          rw [dist_eq_norm]; exact norm_le_norm_add_norm_sub' _ _
        have h5 : polyScale n z ≤ 1 + 1 / n - ‖z‖ := by
          have : (0 : ℝ) ≤ 1 / n := by positivity
          exact max_le (by linarith) (by linarith)
        exact hw (by linarith)
      simp [this]
  calc ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ z, ∫⁻ w, F z w ∂volume ∂ν := lintegral_mono h1
    _ = ∫⁻ w, ∫⁻ z, F z w ∂ν := lintegral_lintegral_swap hFm.aemeasurable
    _ ≤ C * ENNReal.ofReal M * ∫⁻ w in ball (0 : ℂ) (1 + 1 / n), ‖p.eval w‖ₑ ^ 2 := by
        refine (lintegral_mono h3).trans_eq ?_
        rw [lintegral_indicator measurableSet_ball, lintegral_const_mul _
          (p.continuous.measurable.eNorm.pow_const 2)]
    _ ≤ C * ENNReal.ofReal M * (ENNReal.ofReal (Real.exp 4) *
          ∫⁻ w in ball (0 : ℂ) 1, ‖p.eval w‖ₑ ^ 2) :=
        mul_le_mul_right (setLIntegral_ball_one_add_le hn hp) _
    _ = _ := by
        rw [show (((M * Real.exp 4).toNNReal : ℝ≥0) : ℝ≥0∞) =
          ENNReal.ofReal M * ENNReal.ofReal (Real.exp 4) from
          ENNReal.ofReal_mul (by positivity)]
        ring

/-- Testing the Carleson inequality with the normalized kernel: a set on which the kernel is at
least `m` has measure at most `π C / m²`. -/
private lemma measure_le_of_le_normKernelN {C : ℝ≥0} {n : ℕ} {μ : Measure ℂ}
    (h : ∀ p : ℂ[X], p.natDegree ≤ n → ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ^ 2 ∂μ ≤
      C * ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ^ 2)
    (w : ℂ) {S : Set ℂ} (hS : MeasurableSet S) (hS1 : S ⊆ ball 0 1) {m : ℝ} (hm : 0 < m)
    (hmS : ∀ z ∈ S, m ≤ ‖normKernelN n z w‖) :
    μ S ≤ C * ENNReal.ofReal (Real.pi / m ^ 2) := by
  obtain ⟨q, hq, hqe⟩ := exists_polynomial_eq_normKernelN n w
  have hnorm : ∫⁻ z in ball (0 : ℂ) 1, ‖q.eval z‖ₑ ^ 2 = ENNReal.ofReal Real.pi := by
    have h1 := bergmanSq_normKernelN n w
    simp only [← hqe] at h1
    unfold bergmanSq at h1
    have := ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans h1)
    rwa [inv_inv] at this
  have hm2 : ENNReal.ofReal (m ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h2 : ENNReal.ofReal (m ^ 2) * μ S ≤ C * ENNReal.ofReal Real.pi := by
    calc ENNReal.ofReal (m ^ 2) * μ S = ∫⁻ _ in S, ENNReal.ofReal (m ^ 2) ∂μ :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in S, ‖q.eval z‖ₑ ^ 2 ∂μ := by
          refine setLIntegral_mono' hS fun z hz ↦ ?_
          rw [ENNReal.ofReal_pow hm.le, ← ofReal_norm, hqe]
          exact pow_le_pow_left (ENNReal.ofReal_le_ofReal (hmS z hz)) 2
      _ ≤ ∫⁻ z in ball (0 : ℂ) 1, ‖q.eval z‖ₑ ^ 2 ∂μ := lintegral_mono_set hS1
      _ ≤ C * ENNReal.ofReal Real.pi := hnorm ▸ h q hq
  rw [ENNReal.ofReal_div_of_pos (by positivity), ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (Or.inl hm2) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h2

/-- The estimate of the bulk: the Carleson inequality bounds the measure of the discs
`B(z, (1 - |z|²)/2)`. -/
private lemma measure_ball_bulk_le {C : ℝ≥0} {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℂ}
    (h : ∀ p : ℂ[X], p.natDegree ≤ n → ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ^ 2 ∂μ ≤
      C * ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ^ 2)
    {z : ℂ} (hz : z ∈ bulk 3 n) :
    μ (ball z ((1 - ‖z‖ ^ 2) / 2)) ≤
      C * ENNReal.ofReal (25 * Real.pi * (1 - ‖z‖ ^ 2) ^ 2) := by
  have hz1 : ‖z‖ < 1 := by
    have : (0 : ℝ) ≤ 3 / n := by positivity
    have h' : ‖z‖ < 1 - 3 / n := hz
    linarith
  have hd : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hsub : ball z ((1 - ‖z‖ ^ 2) / 2) ⊆ ball 0 1 := by
    refine ball_subset_ball' ?_
    rw [dist_zero_right]
    nlinarith [norm_nonneg z]
  refine (measure_le_of_le_normKernelN h z measurableSet_ball hsub
    (m := 1 / (5 * (1 - ‖z‖ ^ 2))) (by positivity)
    fun w hw ↦ (lemma2_3_i_three hn hz hw).1).trans_eq ?_
  congr 2
  field_simp
  ring

/-- Necessity at the natural scale. -/
theorem exists_polyScale_of_carleson :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ≥0, ∀ (C : ℝ≥0) (n : ℕ), 1 ≤ n → ∀ μ : Measure ℂ,
      (∀ p : ℂ[X], p.natDegree ≤ n → ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ^ 2 ∂μ ≤
        C * ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ^ 2) →
      ∀ z ∈ ball (0 : ℂ) 1,
        μ (ball z (c * polyScale n z) ∩ ball 0 1) ≤ K * C * ENNReal.ofReal (polyScale n z ^ 2) := by
  obtain ⟨K, ε, hK, hε, h23⟩ := lemma2_3_ii (γ := 3) (by norm_num)
  set c := min (1 / 2) (ε / 3)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  set L := max (100 * Real.pi) (max (Real.pi * K ^ 2) (9 * Real.pi))
  have hL0 : 0 ≤ L := le_trans (by positivity) (le_max_left _ _)
  refine ⟨c, hc, L.toNNReal, fun C n hn μ h z hz ↦ ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hω := polyScale_pos hn z
  rw [mem_ball_zero_iff] at hz
  have key : ∀ x y : ℝ, x ≤ L * y → 0 ≤ y →
      (C : ℝ≥0∞) * ENNReal.ofReal x ≤ L.toNNReal * C * ENNReal.ofReal y := by
    intro x y hxy _
    rw [mul_comm (L.toNNReal : ℝ≥0∞), mul_assoc]
    refine mul_le_mul_right ((ENNReal.ofReal_le_ofReal hxy).trans_eq ?_) _
    rw [ENNReal.ofReal_mul hL0]
    rfl
  have hm : MeasurableSet (ball z (c * polyScale n z) ∩ ball 0 1) :=
    measurableSet_ball.inter measurableSet_ball
  by_cases hb : z ∈ bulk 3 n
  · have hb' : ‖z‖ < 1 - 3 / n := hb
    have hω1 : polyScale n z = 1 - ‖z‖ := by
      refine max_eq_right ?_
      have : 1 / (n : ℝ) ≤ 3 / n := by gcongr; norm_num
      linarith
    have hsub : ball z (c * polyScale n z) ∩ ball 0 1 ⊆ ball z ((1 - ‖z‖ ^ 2) / 2) := by
      refine inter_subset_left.trans (ball_subset_ball ?_)
      have h1 : c * polyScale n z ≤ 1 / 2 * polyScale n z :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hω.le
      have h2 : 1 - ‖z‖ ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      linarith
    refine (measure_mono hsub).trans ((measure_ball_bulk_le hn h hb).trans
      (key _ _ ?_ (sq_nonneg _)))
    have h3 : 1 - ‖z‖ ^ 2 ≤ 2 * polyScale n z := by nlinarith [norm_nonneg z]
    have h4 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h5 : (1 - ‖z‖ ^ 2) ^ 2 ≤ (2 * polyScale n z) ^ 2 := pow_le_pow_left₀ h4 h3 2
    have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 25 * Real.pi by positivity)
    have h7 := mul_le_mul_of_nonneg_right (show 100 * Real.pi ≤ L from le_max_left _ _)
      (sq_nonneg (polyScale n z))
    linear_combination h6 + h7
  have hb' : 1 - 3 / (n : ℝ) ≤ ‖z‖ := not_lt.1 hb
  by_cases h3 : 3 < n
  · have ha : z ∈ annulus 3 n := ⟨hb', hz⟩
    have hω3 : polyScale n z ≤ 3 / n := max_le (by gcongr; norm_num) (by linarith)
    have hsub : ball z (c * polyScale n z) ∩ ball 0 1 ⊆ ball z (ε / n) := by
      refine inter_subset_left.trans (ball_subset_ball ?_)
      refine (mul_le_mul (min_le_right _ _) hω3 hω.le (by positivity)).trans_eq ?_
      ring
    refine (measure_le_of_le_normKernelN h z hm inter_subset_right (m := n / K) (by positivity)
      fun w hw ↦ (h23 n (by exact_mod_cast h3) z ha w (hsub hw)).1).trans (key _ _ ?_ (sq_nonneg _))
    have h4 : (1 / (n : ℝ)) ^ 2 ≤ polyScale n z ^ 2 :=
      pow_le_pow_left₀ (by positivity) (one_div_le_polyScale n z) 2
    have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ Real.pi * K ^ 2 by positivity)
    have h6 := mul_le_mul_of_nonneg_right
      (show Real.pi * K ^ 2 ≤ L from (le_max_left _ _).trans (le_max_right _ _))
      (sq_nonneg (polyScale n z))
    refine le_trans (le_of_eq ?_) (h5.trans h6)
    field_simp
  · have h1 := h 1 (by simp)
    simp only [eval_one, eNorm_one, one_pow, setLIntegral_const, one_mul,
      Complex.volume_ball, ENNReal.ofReal_one] at h1
    have hπ : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    rw [hπ] at h1
    refine (measure_mono inter_subset_right).trans (h1.trans (key _ _ ?_ (sq_nonneg _)))
    have hn3 : (n : ℝ) ≤ 3 := by exact_mod_cast not_lt.1 h3
    have h2 : 1 / 3 ≤ polyScale n z :=
      (one_div_le_one_div_of_le hn' hn3).trans (one_div_le_polyScale n z)
    have h4 : (1 / 3 : ℝ) ^ 2 ≤ polyScale n z ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
    have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 9 * Real.pi by positivity)
    have h6 := mul_le_mul_of_nonneg_right
      (show 9 * Real.pi ≤ L from (le_max_right _ _).trans (le_max_right _ _))
      (sq_nonneg (polyScale n z))
    linear_combination h5 + h6

/-- The points of `B(z, 1/n)` near the boundary are covered by a bounded number of discs of the
natural scale. -/
private lemma exists_measure_ball_annulus_le :
    ∃ L : ℝ≥0, ∀ (C : ℝ≥0) (n : ℕ), 1 ≤ n → ∀ μ : Measure ℂ,
      (∀ p : ℂ[X], p.natDegree ≤ n → ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ^ 2 ∂μ ≤
        C * ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ^ 2) →
      ∀ z ∈ annulus 3 n, μ (ball z (1 / n) ∩ ball 0 1) ≤ L * C * ENNReal.ofReal (1 / n ^ 2) := by
  obtain ⟨c, hc, K, hnec⟩ := exists_polyScale_of_carleson
  set N : ℝ := (2 / c + 1) ^ 2 with hN
  refine ⟨N.toNNReal * K * 16, fun C n hn μ h z hz ↦ ?_⟩
  have : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨Γ, hΓ, hsep, hcov⟩ := AnalysisToolkit.exists_subset_separated_cover (d := dist)
    (Γ := ball z (1 / n) ∩ ball 0 1) (δ := c / n) (fun a _ b _ ↦ dist_comm a b)
    (fun a _ ↦ dist_self a) (by positivity)
  have hcard : (Γ.encard : ℝ≥0∞) ≤ ENNReal.ofReal N := by
    have h1 := AnalysisToolkit.encard_inter_ball_le (show 0 < c / n by positivity) hsep z (1 / n)
    rw [inter_eq_left.2 (hΓ.trans inter_subset_left), Complex.finrank_real_complex] at h1
    refine h1.trans_eq (congrArg _ ?_)
    rw [hN]
    field_simp
  have hfin : Γ.Finite := by
    rw [← encard_ne_top_iff]
    intro htop
    rw [htop] at hcard
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hcard)
  have hsub : ball z (1 / n) ∩ ball 0 1 ⊆
      ⋃ y ∈ hfin.toFinset, ball y (c * polyScale n y) ∩ ball 0 1 := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hcov x hx
    refine mem_iUnion₂.2 ⟨y, hfin.mem_toFinset.2 hy, ?_, hx.2⟩
    refine ball_subset_ball ?_ (mem_ball.2 hxy)
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (one_div_le_polyScale n y) hc.le
  have hterm : ∀ y ∈ hfin.toFinset, μ (ball y (c * polyScale n y) ∩ ball 0 1) ≤
      K * C * ENNReal.ofReal (16 * (1 / n ^ 2)) := by
    intro y hy
    have hy' := hΓ (hfin.mem_toFinset.1 hy)
    refine (hnec C n hn μ h y hy'.2).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
    have h1 : polyScale n y ≤ 4 / n := by
      refine max_le (by gcongr; norm_num) ?_
      have h2 := abs_le.1 (abs_norm_sub_norm_le y z)
      have h3 : ‖y - z‖ < 1 / n := by rw [← dist_eq_norm]; exact hy'.1
      have h4 : (4 : ℝ) / n = 3 / n + 1 / n := by ring
      linarith [h2.1, hz.1]
    refine (pow_le_pow_left₀ (polyScale_pos hn y).le h1 2).trans_eq ?_
    ring
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_))
  have hcard' : (hfin.toFinset.card : ℝ≥0∞) ≤ ENNReal.ofReal N := by
    rwa [hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe] at hcard
  rw [nsmul_eq_mul]
  refine (mul_le_mul_left hcard' _).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  push_cast
  rw [show ((N.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal N from rfl]
  ring

/-- **Theorem 2.10**: geometric description of the Carleson sequences for polynomials in the Bergman
space. -/
theorem theorem2_10 (μ : ℕ → Measure ℂ) :
    IsCarlesonSeq μ ↔ ∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ≥0, ∀ n : ℕ, 1 ≤ n →
      (∀ z ∈ bulk γ n,
        μ n (ball z ((1 - ‖z‖ ^ 2) / 2)) ≤ C * ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2)) ∧
      ∀ z ∈ annulus γ n, μ n (ball z (1 / n) ∩ ball 0 1) ≤ C * ENNReal.ofReal (1 / n ^ 2) := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨L, hL⟩ := exists_measure_ball_annulus_le
    refine ⟨3, by norm_num, max ((25 * Real.pi).toNNReal * C) (L * C), fun n hn ↦
      ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩⟩
    · refine (measure_ball_bulk_le hn (hC n hn) hz).trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc, mul_comm (C : ℝ≥0∞)]
      refine mul_le_mul_left ?_ _
      rw [show ENNReal.ofReal (25 * Real.pi) = ((25 * Real.pi).toNNReal : ℝ≥0∞) from rfl,
        ← ENNReal.coe_mul]
      exact ENNReal.coe_le_coe.2 (le_max_left _ _)
    · refine (hL C n hn (μ n) (hC n hn) z hz).trans (mul_le_mul_left ?_ _)
      rw [← ENNReal.coe_mul]
      exact ENNReal.coe_le_coe.2 (le_max_right _ _)
  · rintro ⟨γ, hγ, C, h⟩
    set c := min (1 / 4) (min (γ / 2) (1 / γ))
    have hc : 0 < c := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hc4 : c ≤ 1 / 4 := min_le_left _ _
    have hcγ : c ≤ γ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hcγ' : c ≤ 1 / γ := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨K, hK⟩ := exists_carleson_of_polyScale hc
    refine ⟨K * (4 * C), fun n hn p hp ↦ ?_⟩
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have key := hK (4 * C) n hn (μ n) (fun z hz ↦ ?_) p hp
    · exact_mod_cast key
    rw [mem_ball_zero_iff] at hz
    have := polyScale_pos hn z
    have h1ω : 1 - ‖z‖ ≤ polyScale n z := le_max_right _ _
    have hnω := one_div_le_polyScale n z
    by_cases hb : z ∈ bulk γ n
    · have hb' : ‖z‖ < 1 - γ / n := hb
      have h2 : 1 - ‖z‖ ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      have hrad : c * polyScale n z ≤ (1 - ‖z‖ ^ 2) / 2 := by
        rcases le_total (1 / (n : ℝ)) (1 - ‖z‖) with hl | hl
        · rw [polyScale, max_eq_right hl]
          have := mul_le_mul_of_nonneg_right hc4 (show 0 ≤ 1 - ‖z‖ by linarith)
          linarith
        · rw [polyScale, max_eq_left hl]
          have h3 : c * (1 / n) ≤ (γ / 2) * (1 / n) :=
            mul_le_mul_of_nonneg_right hcγ (by positivity)
          have h4 : (γ / 2) * (1 / (n : ℝ)) = γ / n / 2 := by ring
          linarith
      refine (measure_mono (inter_subset_left.trans (ball_subset_ball hrad))).trans
        (((h n hn).1 z hb).trans ?_)
      have h3 : 1 - ‖z‖ ^ 2 ≤ 2 * polyScale n z := by nlinarith [norm_nonneg z]
      have h4 : 0 ≤ 1 - ‖z‖ ^ 2 := by linarith
      have h5 : (1 - ‖z‖ ^ 2) ^ 2 ≤ 4 * polyScale n z ^ 2 :=
        (pow_le_pow_left₀ h4 h3 2).trans_eq (by ring)
      refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal h5) _).trans_eq ?_
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      push_cast
      ring
    · have hb' : 1 - γ / (n : ℝ) ≤ ‖z‖ := not_lt.1 hb
      have hrad : c * polyScale n z ≤ 1 / n := by
        rw [polyScale, mul_max_of_nonneg _ _ hc.le]
        refine max_le (mul_le_of_le_one_left (by positivity) (by linarith)) ?_
        have h3 : c * (1 - ‖z‖) ≤ (1 / γ) * (γ / n) :=
          mul_le_mul hcγ' (by linarith) (by linarith) (by positivity)
        exact h3.trans_eq (by field_simp)
      refine (measure_mono (inter_subset_inter_left _ (ball_subset_ball hrad))).trans
        (((h n hn).2 z ⟨hb', hz⟩).trans ?_)
      have h5 : 1 / (n : ℝ) ^ 2 ≤ polyScale n z ^ 2 := by
        rw [← one_div_pow]
        exact pow_le_pow_left₀ (by positivity) hnω 2
      refine mul_le_mul' ?_ (ENNReal.ofReal_le_ofReal h5)
      exact_mod_cast le_mul_of_one_le_left (zero_le (a := C)) (by norm_num : (1 : ℝ≥0) ≤ 4)

/-- The upper Marcinkiewicz–Zygmund inequality for `Λ` is the Carleson inequality for the measure
`∑_{λ ∈ Λ} δ_λ / kₙ(λ, λ)` (after (22) in the paper). -/
theorem upperMZAt_iff_carleson (B : ℝ) (n : ℕ) {Λ : Set ℂ} (hΛ : Λ ⊆ ball 0 1) :
    UpperMZAt B n Λ ↔ ∀ p : ℂ[X], p.natDegree ≤ n →
      ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ^ 2
          ∂(Measure.sum fun a : Λ ↦ ‖bergmanKernelN n a a‖ₑ⁻¹ • Measure.dirac (a : ℂ)) ≤
        ENNReal.ofReal (B / Real.pi) * ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ^ 2 := by
  classical
  have hint : ∀ p : ℂ[X], ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ^ 2
      ∂(Measure.sum fun a : Λ ↦ ‖bergmanKernelN n a a‖ₑ⁻¹ • Measure.dirac (a : ℂ)) =
      sampleSum (bergmanKernelN n) Λ (fun z ↦ p.eval z) := by
    intro p
    rw [Measure.restrict_sum _ measurableSet_ball, lintegral_sum_measure]
    refine tsum_congr fun a ↦ ?_
    rw [Measure.restrict_smul, lintegral_smul_measure, restrict_dirac' measurableSet_ball,
      ite_eq_left (hΛ a.property), lintegral_dirac, smul_eq_mul, mul_comm, div_eq_mul_inv]
  have hrhs : ∀ p : ℂ[X], ENNReal.ofReal (B / Real.pi) *
      ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ^ 2 =
      ENNReal.ofReal B * bergmanSq fun z ↦ p.eval z := by
    intro p
    rw [ENNReal.ofReal_div_of_pos Real.pi_pos, bergmanSq, div_eq_mul_inv, mul_assoc]
  unfold UpperMZAt
  simp only [hint, hrhs]

end MZPolynomials
