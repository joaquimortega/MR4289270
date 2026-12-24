/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.Polar
public import MZPolynomials.Defs
import MZPolynomials.SampleSum

/-!
# Basic facts on the Bergman space

Section 2.1 of the paper: the norm in terms of the Taylor coefficients (6), the mass of a polynomial
in a disc (7), the inequalities (8), Corollary 2.1, and the density of the polynomials.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- The lower bound in (8): `e^{-2γ} ≤ (1 - γ/n)ⁿ` for `n ≥ 2γ`. -/
theorem exp_neg_two_mul_le_pow {γ : ℝ} {n : ℕ} (hγ : 0 ≤ γ) (hn : 2 * γ ≤ n) :
    Real.exp (-(2 * γ)) ≤ (1 - γ / n) ^ n := by
  have hx0 : 0 ≤ γ / n := by positivity
  have hx : γ / n ≤ 1 / 2 := by
    rcases n.eq_zero_or_pos with rfl | hn0
    · simp
    · rw [div_le_iff₀ (by exact_mod_cast hn0)]
      linarith
  have he : Real.exp (-(2 * (γ / n))) ≤ 1 - γ / n := by
    have hc := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-1 : ℝ))
      (show (0 : ℝ) ≤ 1 - 2 * (γ / n) by linarith) (show (0 : ℝ) ≤ 2 * (γ / n) by linarith)
      (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_neg_one, Real.exp_zero, mul_one] at hc
    have h1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp 1])
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (γ / n) by linarith)
    linarith
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le he n)
  rw [← Real.exp_natCast_mul, Real.exp_le_exp]
  rcases n.eq_zero_or_pos with rfl | hn0
  · simpa using hγ
  · have : (n : ℝ) ≠ 0 := by positivity
    exact le_of_eq (by field_simp)

/-- The upper bound in (8): `(1 - γ/n)ⁿ ≤ e^{-γ}` for `n ≥ γ`. -/
theorem pow_le_exp_neg {γ : ℝ} {n : ℕ} (hn : γ ≤ n) : (1 - γ / n) ^ n ≤ Real.exp (-γ) := by
  rcases n.eq_zero_or_pos with rfl | hn0
  · simpa using hn
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have h0 : 0 ≤ 1 - γ / n := sub_nonneg.2 ((div_le_one hn').2 hn)
    refine (pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) n).trans (le_of_eq ?_)
    rw [← Real.exp_natCast_mul]
    congr 1
    field_simp

/-- Parseval's identity for an absolutely convergent Fourier series with nonnegative
frequencies. -/
private lemma hasSum_sq_norm_tsum_fourier {T : ℝ} [Fact (0 < T)] {c : ℕ → ℂ}
    (hc : Summable fun j ↦ ‖c j‖) :
    HasSum (fun j ↦ ‖c j‖ ^ 2) (∫ θ, ‖(∑' j : ℕ, c j • AddCircle.fourier (j : ℤ) :
      C(AddCircle T, ℂ)) θ‖ ^ 2 ∂AddCircle.haarAddCircle) := by
  -- copied from MR3885157, `ContractiveBergman/OneVar.lean`
  set F : C(AddCircle T, ℂ) := ∑' j : ℕ, c j • AddCircle.fourier (j : ℤ)
  have hFs : Summable fun j : ℕ ↦ c j • (AddCircle.fourier (j : ℤ) : C(AddCircle T, ℂ)) := by
    refine Summable.of_norm (hc.congr fun j ↦ ?_)
    rw [norm_smul, AddCircle.fourier_norm, mul_one]
  set e : ℕ → Lp ℂ 2 (AddCircle.haarAddCircle (T := T)) := fun j ↦ AddCircle.fourierLp 2 (j : ℤ)
  have he : Orthonormal ℂ e := AddCircle.orthonormal_fourier.comp _ Nat.cast_injective
  set x := ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := T)) ℂ F with hxdef
  have hx : HasSum (fun j ↦ c j • e j) x := by
    have := (ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := T)) ℂ).hasSum hFs.hasSum
    refine this.congr_fun fun j ↦ ?_
    rw [map_smul]
  have hpars : HasSum (fun j ↦ ‖c j‖ ^ 2) (‖x‖ ^ 2) := by
    refine (hx.norm.pow 2).congr fun u ↦ ?_
    have h := he.inner_sum c c u
    rw [inner_self_eq_norm_sq_to_K] at h
    have h' : ((‖∑ j ∈ u, c j • e j‖ ^ 2 : ℝ) : ℂ) = ((∑ j ∈ u, ‖c j‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact h.trans (Finset.sum_congr rfl fun j _ ↦ Complex.conj_mul' _)
    exact_mod_cast h'
  have hnorm : ‖x‖ ^ 2 = ∫ θ, ‖F θ‖ ^ 2 ∂AddCircle.haarAddCircle := by
    rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner x x)]
    refine integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
      (AddCircle.haarAddCircle (T := T)) F).mono fun θ hθ ↦ ?_)
    change RCLike.re (inner ℂ (x θ) (x θ)) = _
    rw [hxdef, hθ, ← norm_sq_eq_re_inner]
  rwa [hnorm] at hpars

/-- Parseval's identity on the circle of radius `r`, for a power series which converges absolutely
there. -/
private lemma lintegral_circleMap_enorm_sq {a : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hsum : Summable fun j ↦ ‖a j‖ * r ^ j)
    (hf : ∀ z : ℂ, ‖z‖ = r → HasSum (fun k ↦ a k * z ^ k) (f z)) :
    ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖f (circleMap 0 r θ)‖ₑ ^ 2 =
      ENNReal.ofReal (2 * Real.pi) * ∑' k : ℕ, ‖a k‖ₑ ^ 2 * ENNReal.ofReal (r ^ (2 * k)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  set c : ℕ → ℂ := fun j ↦ a j * (r : ℂ) ^ j with hcdef
  have hcn (j : ℕ) : ‖c j‖ = ‖a j‖ * r ^ j := by
    rw [hcdef, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]
  have hc : Summable fun j ↦ ‖c j‖ := by simpa only [hcn] using hsum
  set F : C(AddCircle (2 * Real.pi), ℂ) := ∑' j : ℕ, c j • AddCircle.fourier (j : ℤ)
  have hFs : Summable fun j : ℕ ↦
      c j • (AddCircle.fourier (j : ℤ) : C(AddCircle (2 * Real.pi), ℂ)) := by
    refine Summable.of_norm (hc.congr fun j ↦ ?_)
    rw [norm_smul, AddCircle.fourier_norm, mul_one]
  have hF (θ : ℝ) : F (θ : AddCircle (2 * Real.pi)) = f (circleMap 0 r θ) := by
    have h1 := (ContinuousMap.evalCLM ℂ (θ : AddCircle (2 * Real.pi))).hasSum hFs.hasSum
    have hmem : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_nonneg hr]
    refine h1.unique ((hf _ hmem).congr_fun fun j ↦ ?_)
    change c j * AddCircle.fourier (j : ℤ) (θ : AddCircle (2 * Real.pi)) = _
    rw [AddCircle.fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow,
      AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp,
      circleMap_zero, mul_pow, hcdef]
    ring
  have hI : Integrable (fun θ ↦ ‖F θ‖ ^ 2) (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    (F.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpars : HasSum (fun j ↦ ‖c j‖ ^ 2) (∫ θ, ‖F θ‖ ^ 2 ∂AddCircle.haarAddCircle) :=
    hasSum_sq_norm_tsum_fourier hc
  have hterm (k : ℕ) : ‖a k‖ₑ ^ 2 * ENNReal.ofReal (r ^ (2 * k)) = ENNReal.ofReal (‖c k‖ ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      hcn, mul_pow, ← pow_mul, mul_comm k]
  have hvol : ∫⁻ x : AddCircle (2 * Real.pi), ENNReal.ofReal (‖F x‖ ^ 2) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ x, ENNReal.ofReal (‖F x‖ ^ 2) ∂AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, lintegral_smul_measure, smul_eq_mul]
  have hpre := AddCircle.lintegral_preimage (2 * Real.pi) 0
    fun x ↦ ENNReal.ofReal (‖F x‖ ^ 2)
  rw [zero_add] at hpre
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hpars.summable, hpars.tsum_eq,
    ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ ↦ by positivity),
    ← hvol, ← hpre]
  refine lintegral_congr fun θ ↦ ?_
  rw [hF, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- The integral of `|f|²` in a disc centred at `0`, in terms of the Taylor coefficients. -/
theorem setLIntegral_ball_of_hasSum {a : ℕ → ℂ} {f : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun k ↦ a k * z ^ k) (f z)) :
    ∫⁻ z in ball (0 : ℂ) R, ‖f z‖ₑ ^ 2 =
      ENNReal.ofReal Real.pi *
        ∑' k : ℕ, ‖a k‖ₑ ^ 2 * ENNReal.ofReal (R ^ (2 * k + 2) / (k + 1)) := by
  have hsum {r : ℝ} (hr : 0 ≤ r) (hrR : r < R) : Summable fun j ↦ ‖a j‖ * r ^ j := by
    obtain ⟨s, hrs, hsR⟩ := exists_between hrR
    have hs : 0 ≤ s := hr.trans hrs.le
    have hmem : (s : ℂ) ∈ ball (0 : ℂ) R := by
      rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs]
    have hrad : (s.toNNReal : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
      refine (FormalMultilinearSeries.ofScalars ℂ a).le_radius_of_tendsto (l := 0) ?_
      refine (hf _ hmem).summable.tendsto_atTop_zero.norm.congr (fun n ↦ ?_) |>.trans (by simp)
      rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hs, Real.coe_toNNReal _ hs]
    have hlt : (r.toNNReal : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℂ a).radius :=
      (ENNReal.coe_lt_coe.2 ((Real.toNNReal_lt_toNNReal_iff (hr.trans_lt hrs)).2 hrs)).trans_le hrad
    refine ((FormalMultilinearSeries.ofScalars ℂ a).summable_norm_mul_pow hlt).congr fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal _ hr]
  have hcont : ContinuousOn f (ball 0 R) := by
    intro z hz
    obtain ⟨r, hzr, hrR⟩ := exists_between (mem_ball_zero_iff.1 hz)
    have hr : 0 ≤ r := (norm_nonneg z).trans hzr.le
    have h : ContinuousOn (fun w ↦ ∑' k, a k * w ^ k) (closedBall 0 r) :=
      continuousOn_tsum (fun k ↦ by fun_prop) (hsum hr hrR) fun k w hw ↦ by
        rw [norm_mul, norm_pow]
        gcongr
        exact mem_closedBall_zero_iff.1 hw
    have h' : ContinuousOn f (closedBall 0 r) := h.congr fun w hw ↦
      (hf w (closedBall_subset_ball hrR hw)).tsum_eq.symm
    refine (h'.continuousAt ?_).continuousWithinAt
    exact Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzr))
      ball_subset_closedBall
  classical
  set g : ℂ → ℝ≥0∞ := (ball 0 R).piecewise (fun z ↦ ‖f z‖ₑ ^ 2) 0 with hgdef
  have hg : Measurable g :=
    ((ENNReal.continuous_pow 2).comp_continuousOn hcont.eNorm).measurable_piecewise
      continuousOn_const measurableSet_ball
  have hfg : ∫⁻ z in ball (0 : ℂ) R, ‖f z‖ₑ ^ 2 = ∫⁻ z in ball (0 : ℂ) R, g z :=
    setLIntegral_congr_fun measurableSet_ball fun z hz ↦ by simp [hgdef, hz]
  have hcirc : ∀ s ∈ Ioo (0 : ℝ) R,
      ENNReal.ofReal s * ∫⁻ θ in Ioc 0 (2 * Real.pi), g (circleMap 0 s θ) =
      ∑' k : ℕ, ENNReal.ofReal (2 * Real.pi) * ‖a k‖ₑ ^ 2 * ENNReal.ofReal (s ^ (2 * k + 1)) := by
    intro s hs
    have hmem (z : ℂ) (hz : ‖z‖ = s) : z ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, hz]; exact hs.2
    have h1 (θ : ℝ) : g (circleMap 0 s θ) = ‖f (circleMap 0 s θ)‖ₑ ^ 2 := by
      have := hmem (circleMap 0 s θ) (by rw [norm_circleMap_zero, abs_of_pos hs.1])
      simp [hgdef, this]
    simp_rw [h1]
    rw [lintegral_circleMap_enorm_sq hs.1.le (hsum hs.1.le hs.2) fun z hz ↦ hf z (hmem z hz),
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [pow_succ' s, ENNReal.ofReal_mul hs.1.le]
    ring
  have hint (k : ℕ) : ∫⁻ s in Ioo (0 : ℝ) R, ENNReal.ofReal (s ^ (2 * k + 1)) =
      ENNReal.ofReal (R ^ (2 * k + 2) / (2 * k + 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hR, integral_pow]
    · norm_num [add_assoc, one_add_one_eq_two]
    · exact ((continuous_pow _).integrableOn_Icc (a := 0) (b := R)).mono_set Ioo_subset_Icc_self
    · exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ pow_nonneg hs.1.le _
  rw [hfg, AnalysisToolkit.setLIntegral_ball_eq_lintegral_circleMap 0 R hg,
    setLIntegral_congr_fun measurableSet_Ioo hcirc, lintegral_tsum fun k ↦ by fun_prop,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_const_mul _ (by fun_prop), hint, mul_right_comm, mul_left_comm,
    ← ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal _) (‖a k‖ₑ ^ 2), mul_left_comm,
    mul_left_comm (ENNReal.ofReal Real.pi), ← ENNReal.ofReal_mul Real.pi_pos.le]
  congr 2
  field_simp

/-- The norm of the Bergman space in terms of the Taylor coefficients, (6). -/
theorem bergmanSq_of_hasSum {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k ↦ a k * z ^ k) (f z)) :
    bergmanSq f = ∑' k : ℕ, ‖a k‖ₑ ^ 2 / ((k : ℝ≥0∞) + 1) := by
  have hπ : ENNReal.ofReal Real.pi ≠ 0 := by simp [Real.pi_pos]
  rw [bergmanSq, setLIntegral_ball_of_hasSum zero_le_one hf, ← mul_assoc,
    ENNReal.inv_mul_cancel hπ ENNReal.ofReal_ne_top, one_mul]
  refine tsum_congr fun k ↦ ?_
  rw [one_pow, one_div, ENNReal.ofReal_inv_of_pos (by positivity), div_eq_mul_inv,
    ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_natCast,
    ENNReal.ofReal_one]

/-- The Taylor series of a polynomial is the finite sum of its monomials. -/
private lemma hasSum_coeff_mul_pow (p : ℂ[X]) (z : ℂ) :
    HasSum (fun k ↦ p.coeff k * z ^ k) (p.eval z) := by
  rw [p.eval_eq_sum_range]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [p.coeff_eq_zero_of_natDegree_lt (by simpa using hk), zero_mul]

/-- The norm of a polynomial on a disc `B_ρ`, any `ρ ≥ 0` (before (7) in the paper). -/
theorem setLIntegral_ball_eval (p : ℂ[X]) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫⁻ z in ball (0 : ℂ) ρ, ‖p.eval z‖ₑ ^ 2 =
      ENNReal.ofReal (Real.pi * ∑ k ∈ Finset.range (p.natDegree + 1),
        ‖p.coeff k‖ ^ 2 * ρ ^ (2 * k + 2) / (k + 1)) := by
  rw [setLIntegral_ball_of_hasSum hρ fun z _ ↦ hasSum_coeff_mul_pow p z,
    tsum_eq_sum (s := Finset.range (p.natDegree + 1)) fun k hk ↦ by
      rw [p.coeff_eq_zero_of_natDegree_lt (by simpa using hk)]; simp,
    ENNReal.ofReal_mul Real.pi_pos.le,
    ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    mul_div_assoc]

/-- The normalized mass of a polynomial on the disc `B_ρ`, as a finite sum. -/
private lemma inv_pi_mul_setLIntegral_ball_eval (p : ℂ[X]) {n : ℕ} (hp : p.natDegree ≤ n) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z in ball (0 : ℂ) ρ, ‖p.eval z‖ₑ ^ 2 =
      ENNReal.ofReal (∑ k ∈ Finset.range (n + 1),
        ‖p.coeff k‖ ^ 2 * ρ ^ (2 * k + 2) / (k + 1)) := by
  have hπ : ENNReal.ofReal Real.pi ≠ 0 := by simp [Real.pi_pos]
  rw [setLIntegral_ball_eval p hρ, ENNReal.ofReal_mul Real.pi_pos.le, ← mul_assoc,
    ENNReal.inv_mul_cancel hπ ENNReal.ofReal_ne_top, one_mul]
  congr 1
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk ↦ ?_
  rw [p.coeff_eq_zero_of_natDegree_lt (by simpa using hk)]
  simp

/-- The Bergman norm of a polynomial of degree at most `n`, as a finite sum. -/
private lemma bergmanSq_eval_of_le (p : ℂ[X]) {n : ℕ} (hp : p.natDegree ≤ n) :
    bergmanSq (fun z ↦ p.eval z) =
      ENNReal.ofReal (∑ k ∈ Finset.range (n + 1), ‖p.coeff k‖ ^ 2 / (k + 1)) := by
  simpa [bergmanSq] using inv_pi_mul_setLIntegral_ball_eval p hp zero_le_one

/-- The Bergman norm of a polynomial in terms of its coefficients. -/
theorem bergmanSq_eval (p : ℂ[X]) :
    bergmanSq (fun z ↦ p.eval z) =
      ENNReal.ofReal (∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ ^ 2 / (k + 1)) := by
  exact bergmanSq_eval_of_le p le_rfl

/-- Polynomials belong to the Bergman space. -/
theorem memBergman_eval (p : ℂ[X]) : MemBergman fun z ↦ p.eval z := by
  refine ⟨p.differentiable.differentiableOn, ?_⟩
  rw [bergmanSq_eval]
  exact ENNReal.ofReal_lt_top

/-- Inequality (7): the mass of a polynomial of degree at most `n` in the disc `B_ρ`, `ρ ≤ 1`. -/
theorem pow_mul_bergmanSq_le {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) :
    ENNReal.ofReal (ρ ^ (2 * n + 2)) * bergmanSq (fun z ↦ p.eval z) ≤
      (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z in ball (0 : ℂ) ρ, ‖p.eval z‖ₑ ^ 2 := by
  rw [inv_pi_mul_setLIntegral_ball_eval p hp hρ, bergmanSq_eval_of_le p hp,
    ← ENNReal.ofReal_mul (by positivity), Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun k hk ↦ ?_)
  have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
  rw [mul_div_assoc', mul_comm (ρ ^ (2 * n + 2))]
  gcongr ?_ / _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ hρ1 (by omega)) (by positivity)

/-- The counterpart of (7) for a disc larger than the unit disc. It is needed in the proof of
Theorem 2.9, since the discs `B(λ, 1/n)` are not contained in the unit disc. -/
theorem setLIntegral_ball_le_pow_mul_bergmanSq {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) {ρ : ℝ}
    (hρ : 1 ≤ ρ) :
    (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z in ball (0 : ℂ) ρ, ‖p.eval z‖ₑ ^ 2 ≤
      ENNReal.ofReal (ρ ^ (2 * n + 2)) * bergmanSq fun z ↦ p.eval z := by
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  rw [inv_pi_mul_setLIntegral_ball_eval p hp hρ0, bergmanSq_eval_of_le p hp,
    ← ENNReal.ofReal_mul (by positivity), Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun k hk ↦ ?_)
  have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
  rw [mul_div_assoc', mul_comm (ρ ^ (2 * n + 2))]
  gcongr

/-- **Corollary 2.1**, first inequality: the mass of a polynomial near the boundary. -/
theorem corollary2_1 {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : γ ≤ n) {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z in annulus γ n, ‖p.eval z‖ₑ ^ 2 ≤
      ENNReal.ofReal (1 - (1 - γ / n) ^ (2 * n + 2)) * bergmanSq fun z ↦ p.eval z := by
  have hn0 : (0 : ℝ) < n := hγ.trans_le hn
  set ρ : ℝ := 1 - γ / n with hρdef
  have hρ0 : 0 ≤ ρ := sub_nonneg.2 ((div_le_one hn0).2 hn)
  have hρ1 : ρ ≤ 1 := sub_le_self _ (by positivity)
  have hunion : ball (0 : ℂ) 1 = ball 0 ρ ∪ annulus γ n := by
    ext z
    simp only [annulus, ← hρdef, mem_union, mem_ball_zero_iff, mem_ofPred_eq]
    constructor
    · intro h
      exact (lt_or_ge ‖z‖ ρ).imp_right fun h' ↦ ⟨h', h⟩
    · rintro (h | h)
      exacts [h.trans_le hρ1, h.2]
  have hdisj : Disjoint (ball (0 : ℂ) ρ) (annulus γ n) :=
    disjoint_left.2 fun z hz h ↦ (mem_ball_zero_iff.1 hz).not_ge h.1
  have hmeas : MeasurableSet (annulus γ n) :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have h1 := inv_pi_mul_setLIntegral_ball_eval p hp zero_le_one
  rw [hunion, lintegral_union hmeas hdisj, mul_add, inv_pi_mul_setLIntegral_ball_eval p hp hρ0]
    at h1
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ((add_comm _ _).trans h1),
    ← ENNReal.ofReal_sub _ (Finset.sum_nonneg fun k _ ↦ by positivity),
    bergmanSq_eval_of_le p hp,
    ← ENNReal.ofReal_mul (sub_nonneg.2 (pow_le_one₀ hρ0 hρ1))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sub_mul, one_mul, Finset.mul_sum]
  simp only [one_pow, mul_one]
  refine sub_le_sub_left (Finset.sum_le_sum fun k hk ↦ ?_) _
  have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
  rw [mul_div_assoc', mul_comm (ρ ^ (2 * n + 2))]
  gcongr ?_ / _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1 (by omega)) (by positivity)

/-- **Corollary 2.1**, second inequality. -/
theorem corollary2_1_const {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 2 * γ ≤ n) :
    1 - (1 - γ / n) ^ (2 * n + 2) ≤ 1 - Real.exp (-(4 * γ)) / 4 := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hx : γ / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn0]
    linarith
  have h1 := exp_neg_two_mul_le_pow hγ.le hn
  have h2 : Real.exp (-(4 * γ)) = Real.exp (-(2 * γ)) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  have h3 : Real.exp (-(4 * γ)) / 4 ≤ (1 - γ / n) ^ (2 * n + 2) := by
    rw [h2, pow_add, mul_comm 2 n, pow_mul, div_eq_mul_one_div]
    gcongr
    nlinarith
  linarith

/-- **Corollary 2.1**, last part: for small `γ` the mass near the boundary is small, uniformly in
the degree. -/
theorem corollary2_1_small {ε : ℝ} (hε : 0 < ε) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (n : ℕ) (p : ℂ[X]), p.natDegree ≤ n →
      (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z in annulus γ n, ‖p.eval z‖ₑ ^ 2 ≤
        ENNReal.ofReal ε * bergmanSq fun z ↦ p.eval z := by
  refine ⟨min 1 (ε / 4), lt_min one_pos (by positivity), fun γ hγ hγ₀ n p hp ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn0
  · have : annulus γ 0 = ∅ :=
      eq_empty_of_forall_notMem fun z hz ↦ by
        simp only [annulus, Nat.cast_zero, div_zero, sub_zero, mem_ofPred_eq] at hz
        exact hz.1.not_gt hz.2
    simp [this]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hγ1 : γ ≤ 1 := hγ₀.trans (min_le_left _ _)
  have hγε : γ ≤ ε / 4 := hγ₀.trans (min_le_right _ _)
  refine (corollary2_1 hγ (hγ1.trans hn1) hp).trans ?_
  gcongr
  have hx : γ / n ≤ 1 := (div_le_one (by positivity)).2 (hγ1.trans hn1)
  have hB := one_add_mul_le_pow (a := -(γ / n)) (by linarith) (2 * n + 2)
  have h4 : ((2 * n + 2 : ℕ) : ℝ) * (γ / n) ≤ 4 * γ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at hB
  linarith

/-- `|f + g|² ≤ 2 |f|² + 2 |g|²` for the Bergman norm. -/
theorem bergmanSq_add_le {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    bergmanSq (fun z ↦ f z + g z) ≤ 2 * bergmanSq f + 2 * bergmanSq g := by
  have hm : AEMeasurable (fun z ↦ 2 * ‖f z‖ₑ ^ 2) (volume.restrict (ball (0 : ℂ) 1)) :=
    ((hf.continuousOn.aemeasurable measurableSet_ball).eNorm.pow_const 2).const_mul 2
  have h : ∫⁻ z in ball (0 : ℂ) 1, ‖f z + g z‖ₑ ^ 2 ≤
      2 * (∫⁻ z in ball (0 : ℂ) 1, ‖f z‖ₑ ^ 2) + 2 * ∫⁻ z in ball (0 : ℂ) 1, ‖g z‖ₑ ^ 2 := by
    refine (lintegral_mono fun z ↦ enorm_add_sq_le (f z) (g z)).trans_eq ?_
    rw [lintegral_add_left' hm, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  rw [bergmanSq, bergmanSq, bergmanSq, mul_left_comm 2, mul_left_comm 2, ← mul_add]
  gcongr

/-- The polynomials are dense in the Bergman space. -/
theorem exists_polynomial_bergmanSq_sub_lt {f : ℂ → ℂ} (hf : MemBergman f) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], bergmanSq (fun z ↦ f z - p.eval z) < ENNReal.ofReal ε := by
  set a : ℕ → ℂ := fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0 with ha
  have hfa : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k ↦ a k * z ^ k) (f z) := fun z hz ↦ by
    refine (Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hz).congr_fun fun k ↦ ?_
    simp only [ha, sub_zero, smul_eq_mul]
    ring
  have hfin : ∑' k : ℕ, ‖a k‖ₑ ^ 2 / ((k : ℝ≥0∞) + 1) ≠ ∞ :=
    bergmanSq_of_hasSum hfa ▸ hf.bergmanSq_lt_top.ne
  obtain ⟨N, hN⟩ := ((ENNReal.tendsto_sum_nat_add _ hfin).eventually_lt_const
    (ENNReal.ofReal_pos.2 hε)).exists
  set p : ℂ[X] := ∑ k ∈ Finset.range N, C (a k) * X ^ k with hpdef
  have hcoeff (k : ℕ) : p.coeff k = if k < N then a k else 0 := by
    simp [hpdef]
  have hsub : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun k ↦ (a k - p.coeff k) * z ^ k) (f z - p.eval z) := fun z hz ↦ by
    simp only [sub_mul]
    exact (hfa z hz).sub (hasSum_coeff_mul_pow p z)
  refine ⟨p, ?_⟩
  rw [bergmanSq_of_hasSum hsub]
  refine (Summable.sum_add_tsum_nat_add'
    (f := fun k : ℕ ↦ ‖a k - p.coeff k‖ₑ ^ 2 / ((k : ℝ≥0∞) + 1)) (k := N)
    CompleteLattice.summable).symm.trans_lt ?_
  rw [Finset.sum_eq_zero fun k hk ↦ by simp [hcoeff, Finset.mem_range.1 hk], zero_add]
  simpa [hcoeff] using hN

end MZPolynomials
