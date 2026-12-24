/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZPolynomials.BergmanNorm
public import MZPolynomials.SampleSum

/-!
# Basic facts on the Hardy space

Section 3.1 of the paper: the norm in terms of the coefficients, dilations (30), the kernels (31)
and (32), and Lemma 3.1. -/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- The mean over the circle of radius `ρ` is the mean of the dilate over the unit circle. -/
private lemma circleAverage_eq_dilate (g : ℂ → ℝ) (ρ : ℝ) :
    Real.circleAverage g 0 ρ = Real.circleAverage (fun z ↦ g (ρ * z)) 0 1 := by
  simp [Real.circleAverage_def, circleMap_zero]

/-- Parseval's identity for a polynomial on the circle of radius `ρ`, with any bound of the
degree. -/
private lemma circleAverage_eq_sum_range {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) (ρ : ℝ) :
    Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 ρ =
      ∑ k ∈ Finset.range (n + 1), ‖p.coeff k‖ ^ 2 * ρ ^ (2 * k) := by
  set q := p.comp (C (ρ : ℂ) * X) with hq
  have hc (k : ℕ) : ‖q.coeff k‖ ^ 2 = ‖p.coeff k‖ ^ 2 * ρ ^ (2 * k) := by
    rw [hq, comp_C_mul_X_coeff, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, ← pow_mul, mul_comm k, pow_mul |ρ|, sq_abs, ← pow_mul]
  have hsub : q.support ⊆ Finset.range (n + 1) := fun k hk ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine le_trans (le_natDegree_of_ne_zero fun h0 ↦ ?_) hp
    rw [mem_support_iff, hq, comp_C_mul_X_coeff, h0, zero_mul] at hk
    exact hk rfl
  rw [circleAverage_eq_dilate, ← Finset.sum_congr rfl fun k _ ↦ hc k,
    ← Finset.sum_subset hsub fun k _ hk ↦ by simp [notMem_support_iff.1 hk],
    sum_sq_norm_coeff_eq_circleAverage]
  simp [hq]

/-- The coefficients of a power series which converges in the disc are absolutely summable on every
circle of radius `r < 1`. -/
private lemma summable_norm_mul_pow {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k ↦ a k * z ^ k) (f z)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) : Summable fun k ↦ ‖a k‖ * r ^ k := by
  obtain ⟨t, hrt, ht1⟩ := exists_between hr1
  have ht0 : 0 < t := hr0.trans_lt hrt
  have hmem : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht0.le]
  obtain ⟨M, hM⟩ := (hf _ hmem).summable.tendsto_atTop_zero.norm.bddAbove_range
  have hM' (k : ℕ) : ‖a k‖ * t ^ k ≤ M := by
    have := hM ⟨k, rfl⟩
    simpa [abs_of_pos ht0] using this
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (div_nonneg hr0 ht0.le)
      ((div_lt_one ht0).2 hrt)).mul_left M)
  calc ‖a k‖ * r ^ k = ‖a k‖ * t ^ k * (r / t) ^ k := by
        rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ ht0.ne']
    _ ≤ M * (r / t) ^ k := by
        gcongr
        exact hM' k

/-- Parseval's identity for a power series on the circle of radius `r < 1`. -/
private lemma hasSum_circleAverage {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k ↦ a k * z ^ k) (f z)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    HasSum (fun k ↦ ‖a k‖ ^ 2 * r ^ (2 * k))
      (Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r) := by
  set P : ℕ → ℂ[X] := fun N ↦ ∑ k ∈ Finset.range N, C (a k) * X ^ k with hP
  have heval (N : ℕ) (z : ℂ) : (P N).eval z = ∑ k ∈ Finset.range N, a k * z ^ k := by
    simp [hP, eval_finsetSum]
  have hcoeff (N k : ℕ) : (P N).coeff k = if k < N then a k else 0 := by
    simp [hP]
  have hpart (N : ℕ) : Real.circleAverage (fun z ↦ ‖(P N).eval z‖ ^ 2) 0 r =
      ∑ k ∈ Finset.range N, ‖a k‖ ^ 2 * r ^ (2 * k) := by
    have hdeg : (P N).natDegree ≤ N :=
      natDegree_sum_le_of_forall_le _ _ fun k hk ↦
        (natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range.1 hk).le
    rw [circleAverage_eq_sum_range hdeg, Finset.sum_range_succ, hcoeff, ite_eq_right (lt_irrefl N),
      norm_zero, zero_pow two_ne_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hcoeff, ite_eq_left (Finset.mem_range.1 hk)]
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by positivity]
  simp only [← hpart, Real.circleAverage_def]
  refine Tendsto.const_smul ?_ _
  have hsum := summable_norm_mul_pow hf hr0 hr1
  have hnorm (θ : ℝ) : ‖circleMap 0 r θ‖ = r := by
    rw [norm_circleMap_zero, abs_of_nonneg hr0]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ (∑' k, ‖a k‖ * r ^ k) ^ 2) (Eventually.of_forall fun N ↦ ?_)
    (Eventually.of_forall fun N ↦ Eventually.of_forall fun θ _ ↦ ?_)
    intervalIntegrable_const (Eventually.of_forall fun θ _ ↦ ?_)
  · exact (((P N).continuous.comp (continuous_circleMap 0 r)).norm.pow 2).aestronglyMeasurable
  · rw [norm_pow, norm_norm, heval]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
    simp only [norm_mul, norm_pow, hnorm]
    exact hsum.sum_le_tsum _ fun k _ ↦ by positivity
  · have hmem : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff, hnorm]
    simp only [heval]
    exact ((hf _ hmem).tendsto_sum_nat.norm).pow 2

/-- The norm of `H²(𝔻)` in terms of the Taylor coefficients, (29). -/
theorem hardySq_of_hasSum {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k ↦ a k * z ^ k) (f z)) :
    hardySq f = ∑' k : ℕ, ‖a k‖ₑ ^ 2 := by
  have hmean {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
      ENNReal.ofReal (Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r) =
        ∑' k : ℕ, ‖a k‖ₑ ^ 2 * ENNReal.ofReal (r ^ (2 * k)) := by
    have h := hasSum_circleAverage hf hr.1.le hr.2
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le _)) h.summable]
    refine tsum_congr fun k ↦ ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_) ?_
  · rw [hmean hr]
    refine tsum_le_tsum fun k ↦ mul_le_of_le_one_right' ?_
    exact ENNReal.ofReal_le_one.2 (pow_le_one₀ hr.1.le hr.2.le)
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    have hlim : Tendsto (fun r : ℝ ↦ ∑ k ∈ Finset.range N, ‖a k‖ₑ ^ 2 *
        ENNReal.ofReal (r ^ (2 * k))) (𝓝[<] 1) (𝓝 (∑ k ∈ Finset.range N, ‖a k‖ₑ ^ 2)) := by
      refine tendsto_finsetSum _ fun k _ ↦ ?_
      have h1 : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ (2 * k))) (𝓝[<] 1) (𝓝 1) := by
        have h0 := (ENNReal.continuous_ofReal.comp (continuous_pow (2 * k))).tendsto (1 : ℝ)
        rw [Function.comp_apply, one_pow, ENNReal.ofReal_one] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.pow_ne_top eNorm_ne_top))
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    refine le_trans ?_ (le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) 1) ↦
      ENNReal.ofReal (Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r)) r hr)
    rw [hmean hr]
    exact sum_le_tsum _

/-- The norm (28) of a polynomial is its mean over the unit circle. -/
theorem hardySq_eval_eq_circleAverage (p : ℂ[X]) :
    hardySq (fun z ↦ p.eval z) =
      ENNReal.ofReal (Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1) := by
  have h (z : ℂ) : HasSum (fun k ↦ p.coeff k * z ^ k) (p.eval z) := by
    rw [eval_eq_sum_range]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    rw [coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hk), zero_mul]
  rw [hardySq_of_hasSum fun z _ ↦ h z,
    tsum_eq_sum (s := Finset.range (p.natDegree + 1)) fun k hk ↦ ?_,
    circleAverage_eq_sum_range le_rfl,
    ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hk)]
    simp

/-- The mean of a polynomial over a circle centred at `0`, in terms of the coefficients. -/
theorem circleAverage_norm_eval_sq (p : ℂ[X]) (ρ : ℝ) :
    Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 ρ =
      ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ ^ 2 * ρ ^ (2 * k) :=
  circleAverage_eq_sum_range le_rfl ρ

/-- Polynomials belong to the Hardy space. -/
theorem memHardy_eval (p : ℂ[X]) : MemHardy fun z ↦ p.eval z := by
  refine ⟨p.differentiable.differentiableOn, ?_⟩
  rw [hardySq_eval_eq_circleAverage]
  exact ENNReal.ofReal_lt_top

/-- The estimate before (30): dilations of the polynomials of degree at most `n`. -/
theorem circleAverage_dilation {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) :
    ρ ^ (2 * n) * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 ≤
        Real.circleAverage (fun z ↦ ‖p.eval (ρ * z)‖ ^ 2) 0 1 ∧
      Real.circleAverage (fun z ↦ ‖p.eval (ρ * z)‖ ^ 2) 0 1 ≤
        Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 := by
  rw [← circleAverage_eq_dilate (fun z ↦ ‖p.eval z‖ ^ 2) ρ, circleAverage_eq_sum_range hp,
    circleAverage_eq_sum_range hp, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun k hk ↦ ?_, Finset.sum_le_sum fun k _ ↦ ?_⟩
  · rw [one_pow, mul_one, mul_comm]
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ hρ1 (by lia)) (sq_nonneg _)
  · rw [one_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_one₀ hρ hρ1) (sq_nonneg _)

/-- Inequality (30). -/
theorem circleAverage_dilation_exp {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 2 * γ < n) {p : ℂ[X]}
    (hp : p.natDegree ≤ n) :
    Real.exp (-(4 * γ)) * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 ≤
      Real.circleAverage (fun z ↦ ‖p.eval ((1 - γ / n : ℝ) * z)‖ ^ 2) 0 1 := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hx : γ / n ≤ 1 := (div_le_one hn0).2 (by linarith)
  have hx0 : 0 ≤ γ / n := by positivity
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_)
    (circleAverage_dilation hp (ρ := 1 - γ / n) (by linarith) (by linarith)).1
  · have h := exp_neg_two_mul_le_pow hγ.le hn.le
    have h2 := pow_le_pow_left₀ (Real.exp_pos _).le h 2
    rw [← Real.exp_natCast_mul, ← pow_mul, mul_comm n] at h2
    refine le_of_eq_of_le (congrArg _ ?_) h2
    push_cast
    ring
  · exact Real.circleAverage_nonneg_of_nonneg fun z _ ↦ sq_nonneg _

/-- The closed form (31) of the kernel of `𝒫ₙ`. -/
theorem hardyKernelN_eq (n : ℕ) {z w : ℂ} (h : z * conj w ≠ 1) :
    hardyKernelN n z w = (1 - (z * conj w) ^ (n + 1)) / (1 - z * conj w) := by
  rw [hardyKernelN, geom_sum_eq h, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- `kₙ` is the reproducing kernel of `𝒫ₙ` in the Hardy space. -/
theorem hardyKernelN_reproducing {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (w : ℂ) :
    p.eval w = Real.circleAverage (fun z ↦ p.eval z * conj (hardyKernelN n z w)) 0 1 := by
  have hmono (m : ℤ) : Real.circleAverage (fun z : ℂ ↦ z ^ m) 0 1 = if m = 0 then 1 else 0 := by
    have h1 : (∮ z in C(0, 1), (z - 0)⁻¹ • z ^ m) = ∮ z in C(0, 1), (z - 0) ^ (m - 1) := by
      refine circleIntegral.integral_congr zero_le_one fun z hz ↦ ?_
      have hz0 : z ≠ 0 := ne_of_mem_sphere hz one_ne_zero
      simp only [sub_zero, smul_eq_mul]
      rw [zpow_sub_one₀ hz0, mul_comm]
    rw [Real.circleAverage_eq_circleIntegral one_ne_zero, h1]
    split_ifs with hm
    · simp only [hm, zero_sub, zpow_neg_one]
      rw [circleIntegral.integral_sub_center_inv _ one_ne_zero, smul_eq_mul,
        inv_mul_cancel₀ Complex.two_pi_I_ne_zero]
    · rw [circleIntegral.integral_sub_zpow_of_ne (by lia), smul_zero]
  have hint (j k : ℕ) : CircleIntegrable
      (fun z ↦ p.coeff j * w ^ k * z ^ ((j : ℤ) - k)) 0 1 := by
    refine ContinuousOn.circleIntegrable zero_le_one (continuousOn_const.mul ?_)
    exact continuousOn_id.zpow₀ _ fun z hz ↦ Or.inl (ne_of_mem_sphere hz one_ne_zero)
  have hexp : EqOn (fun z ↦ p.eval z * conj (hardyKernelN n z w))
      (fun z ↦ ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        p.coeff j * w ^ k * z ^ ((j : ℤ) - k)) (sphere 0 |1|) := by
    intro z hz
    rw [abs_one] at hz
    have hz0 : z ≠ 0 := ne_of_mem_sphere hz one_ne_zero
    have hconj : conj z = z⁻¹ :=
      (Complex.inv_eq_conj (mem_sphere_zero_iff_norm.1 hz)).symm
    simp only [hardyKernelN, map_sum, map_pow, map_mul, Complex.conj_conj, hconj]
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zpow_sub₀ hz0, zpow_natCast, zpow_natCast, mul_pow, inv_pow]
    ring
  have hterm (j k : ℕ) :
      Real.circleAverage (fun z ↦ p.coeff j * w ^ k * z ^ ((j : ℤ) - k)) 0 1 =
        if j = k then p.coeff j * w ^ k else 0 := by
    simp only [← smul_eq_mul (a := p.coeff j * w ^ k)]
    rw [Real.circleAverage_fun_smul, hmono]
    simp [sub_eq_zero]
  rw [Real.circleAverage_congr_sphere hexp, Real.circleAverage_fun_sum fun j _ ↦
    CircleIntegrable.fun_sum _ fun k _ ↦ hint j k]
  simp only [Real.circleAverage_fun_sum fun k _ ↦ hint _ k, hterm, Finset.sum_ite_eq]
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_left hj]

/-- `k` is the reproducing kernel (32) of the Hardy space: for a function that is holomorphic in the
disc the scalar product over the circle of radius `r < 1` is `f (r² w)`, and `r → 1` gives `f w`. -/
theorem circleAverage_mul_conj_hardyKernel {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {w : ℂ} (hw : ‖w‖ < 1) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Real.circleAverage (fun z ↦ f z * conj (hardyKernel z w)) 0 r = f (r ^ 2 * w) := by
  rcases hr.1.eq_or_lt with rfl | hr0
  · simp [Real.circleAverage_zero, hardyKernel]
  have habs : |r| = r := abs_of_pos hr0
  have hw' : (r : ℂ) ^ 2 * w ∈ ball (0 : ℂ) |r| := by
    rw [habs, mem_ball_zero_iff, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]
    calc r ^ 2 * ‖w‖ ≤ r * ‖w‖ := by
          gcongr
          exact pow_le_of_le_one hr0.le hr.2.le two_ne_zero
      _ < r := mul_lt_of_lt_one_right hr0 hw
  have hd : DiffContOnCl ℂ f (ball 0 |r|) := by
    refine DifferentiableOn.diffContOnCl (hf.mono ?_)
    rw [habs]
    exact closure_ball_subset_closedBall.trans (closedBall_subset_ball hr.2)
  rw [← hd.circleAverage_smul_div hw']
  refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
  rw [habs, mem_sphere_zero_iff_norm] at hz
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ hr0)
  have hconj : conj z = (r : ℂ) ^ 2 / z := by
    rw [eq_div_iff hz0, mul_comm, Complex.mul_conj', hz]
  have h : conj (hardyKernel z w) = z / (z - (r : ℂ) ^ 2 * w) := by
    simp only [hardyKernel, map_div₀, map_one, map_sub, map_mul, Complex.conj_conj, hconj]
    rw [div_mul_eq_mul_div, one_sub_div hz0, one_div_div]
  simp only [h, sub_zero, smul_eq_mul, mul_comm]

/-- `kₙ → k` pointwise in the disc. -/
theorem tendsto_hardyKernelN {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    Tendsto (fun n ↦ hardyKernelN n z w) atTop (𝓝 (hardyKernel z w)) := by
  have h : ‖z * conj w‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [norm_nonneg z, norm_nonneg w]
  rw [hardyKernel, one_div]
  exact (hasSum_geometric_of_norm_lt_one h).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- The kernel of `𝒫ₙ` on the diagonal, as a real sum. -/
theorem norm_hardyKernelN_self (n : ℕ) (z : ℂ) :
    ‖hardyKernelN n z z‖ = ∑ k ∈ Finset.range (n + 1), ‖z‖ ^ (2 * k) := by
  have h : hardyKernelN n z z = ((∑ k ∈ Finset.range (n + 1), ‖z‖ ^ (2 * k) : ℝ) : ℂ) := by
    simp [hardyKernelN, Complex.mul_conj', pow_mul]
  rw [h, Complex.norm_real, Real.norm_of_nonneg]
  exact Finset.sum_nonneg fun k _ ↦ by positivity

/-- The kernel of `𝒫ₙ` is at least `1` on the diagonal. -/
theorem one_le_norm_hardyKernelN_self (n : ℕ) (z : ℂ) : 1 ≤ ‖hardyKernelN n z z‖ := by
  rw [norm_hardyKernelN_self]
  refine le_of_eq_of_le (by simp) (Finset.single_le_sum (f := fun k ↦ ‖z‖ ^ (2 * k))
    (fun k _ ↦ by positivity) (Finset.mem_range.2 n.succ_pos))

/-- The kernel of the Hardy space on the diagonal. -/
theorem norm_hardyKernel_self {z : ℂ} (hz : ‖z‖ < 1) : ‖hardyKernel z z‖ = 1 / (1 - ‖z‖ ^ 2) := by
  have h : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
  rw [hardyKernel, Complex.mul_conj', norm_div, norm_one, ← Complex.ofReal_pow,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]

/-- The pointwise estimate `|p(w)|² ≤ kₙ(w, w) ‖p‖²`. -/
theorem norm_eval_sq_le_hardy {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (w : ℂ) :
    ‖p.eval w‖ ^ 2 ≤ ‖hardyKernelN n w w‖ * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 := by
  rw [norm_hardyKernelN_self, circleAverage_eq_sum_range hp,
    eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp only [one_pow, mul_one, mul_comm 2, pow_mul]
  rw [mul_comm]
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq _ (fun k ↦ ‖p.coeff k‖) fun k ↦ ‖w‖ ^ k)
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2
  simp

/-- **Lemma 3.1**, (34): the kernel of `𝒫ₙ` is comparable with `n` in the annulus `A_{γ/n}`. -/
theorem lemma3_1 {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 2 * γ < n) {z : ℂ} (hz : z ∈ wideAnnulus γ n) :
    (1 - Real.exp (-(2 * γ))) / (2 * γ) * n ≤ ‖hardyKernelN n z z‖ ∧
      ‖hardyKernelN n z z‖ ≤ Real.exp (4 * γ) / γ * n := by
  have hn0 : (0 : ℝ) < n := by linarith
  set x := γ / n with hx
  have hx0 : 0 < x := by positivity
  have hx2 : x < 1 / 2 := by rw [hx, div_lt_iff₀ hn0]; linarith
  set s := 1 - x with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hs1 : s ^ 2 < 1 := by nlinarith
  set K : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (n + 1), t ^ (2 * k) with hK
  have hmono {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) : K t ≤ K u :=
    Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ ht htu _
  have hgeom : K s = (1 - (s ^ 2) ^ (n + 1)) / (1 - s ^ 2) := by
    simp only [hK, pow_mul]
    rw [geom_sum_eq hs1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hsn : s ^ n ≤ Real.exp (-γ) := pow_le_exp_neg (by linarith)
  have hsn' : Real.exp (-(2 * γ)) ≤ s ^ n := exp_neg_two_mul_le_pow hγ.le hn.le
  rw [norm_hardyKernelN_self]
  change _ ≤ K ‖z‖ ∧ K ‖z‖ ≤ _
  refine ⟨le_trans ?_ (hmono hs0.le hz.1), le_trans (hmono (norm_nonneg _) hz.2) ?_⟩
  · have hnum : 1 - Real.exp (-(2 * γ)) ≤ 1 - (s ^ 2) ^ (n + 1) := by
      have h1 : (s ^ 2) ^ (n + 1) ≤ (s ^ n) ^ 2 := by
        rw [← pow_mul, ← pow_mul]
        exact pow_le_pow_of_le_one hs0.le (by linarith) (by lia)
      have h2 := pow_le_pow_left₀ (pow_nonneg hs0.le n) hsn 2
      rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_neg] at h2
      linarith
    have hden : 1 - s ^ 2 ≤ 2 * x := by nlinarith
    have h0 : 0 ≤ 1 - Real.exp (-(2 * γ)) := by
      have := Real.exp_le_one_iff.2 (show -(2 * γ) ≤ 0 by linarith)
      linarith
    rw [hgeom]
    calc (1 - Real.exp (-(2 * γ))) / (2 * γ) * n = (1 - Real.exp (-(2 * γ))) / (2 * x) := by
          rw [hx]; field_simp
      _ ≤ _ := div_le_div₀ (h0.trans hnum) hnum (by linarith) hden
  · have hrefl : K s⁻¹ = (s ^ (2 * n))⁻¹ * K s := by
      simp only [hK]
      rw [← Finset.sum_range_reflect (fun k ↦ s ^ (2 * k)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rw [inv_pow, show n + 1 - 1 - k = n - k by lia, eq_inv_mul_iff_mul_eq₀ (by positivity),
        mul_inv_eq_iff_eq_mul₀ (by positivity), ← pow_add]
      congr 1
      lia
    have hKs : K s ≤ x⁻¹ := by
      have hden : x ≤ 1 - s ^ 2 := by nlinarith
      rw [hgeom, inv_eq_one_div]
      exact div_le_div₀ zero_le_one (by linarith [pow_nonneg (sq_nonneg s) (n + 1)]) hx0 hden
    have hinv : (s ^ (2 * n))⁻¹ ≤ Real.exp (4 * γ) := by
      rw [inv_le_comm₀ (by positivity) (Real.exp_pos _), ← Real.exp_neg, mul_comm 2, pow_mul]
      refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hsn' 2)
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [hrefl]
    refine (mul_le_mul hinv hKs (Finset.sum_nonneg fun k _ ↦ by positivity)
      (Real.exp_pos _).le).trans_eq ?_
    rw [hx]
    field_simp

/-- **Lemma 3.1**, (35): in the annulus `A_{γ/n}` one can use the weight `1/n`. -/
theorem lemma3_1_sum {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 2 * γ < n) {Λ : Set ℂ}
    (hΛ : Λ ⊆ wideAnnulus γ n) (f : ℂ → ℂ) :
    ENNReal.ofReal ((1 - Real.exp (-(2 * γ))) / (2 * γ)) * sampleSum (hardyKernelN n) Λ f ≤
        ∑' a : Λ, ‖f a‖ₑ ^ 2 / n ∧
      ∑' a : Λ, ‖f a‖ₑ ^ 2 / n ≤
        ENNReal.ofReal (Real.exp (4 * γ) / γ) * sampleSum (hardyKernelN n) Λ f := by
  have hn0 : (0 : ℝ) < n := by linarith
  have h0 : 0 ≤ (1 - Real.exp (-(2 * γ))) / (2 * γ) := by
    have := Real.exp_le_one_iff.2 (show -(2 * γ) ≤ 0 by linarith)
    exact div_nonneg (by linarith) (by linarith)
  have hterm (a : Λ) :
      ENNReal.ofReal ((1 - Real.exp (-(2 * γ))) / (2 * γ)) *
          (‖f a‖ₑ ^ 2 / ‖hardyKernelN n a a‖ₑ) ≤ ‖f a‖ₑ ^ 2 / n ∧
        ‖f a‖ₑ ^ 2 / n ≤
          ENNReal.ofReal (Real.exp (4 * γ) / γ) * (‖f a‖ₑ ^ 2 / ‖hardyKernelN n a a‖ₑ) := by
    obtain ⟨hlow, hup⟩ := lemma3_1 hγ hn (hΛ a.property)
    have hK : 0 < ‖hardyKernelN n a a‖ := one_pos.trans_le (one_le_norm_hardyKernelN_self _ _)
    rw [← ofReal_norm (hardyKernelN n a a), ← ENNReal.ofReal_natCast n,
      div_eq_mul_inv (‖f a‖ₑ ^ 2) (ENNReal.ofReal _),
      div_eq_mul_inv (‖f a‖ₑ ^ 2) (ENNReal.ofReal _), ← ENNReal.ofReal_inv_of_pos hK,
      ← ENNReal.ofReal_inv_of_pos hn0,
      mul_left_comm, mul_left_comm (ENNReal.ofReal (Real.exp (4 * γ) / γ)),
      ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (by positivity)]
    constructor <;> gcongr _ * ENNReal.ofReal ?_
    · rwa [mul_inv_le_iff₀ hK, inv_mul_eq_div, le_div_iff₀ hn0]
    · rwa [← div_eq_mul_inv, le_div_iff₀ hK, inv_mul_le_iff₀ hn0, mul_comm (n : ℝ)]
  simp only [sampleSum, ← ENNReal.tsum_mul_left]
  exact ⟨tsum_le_tsum fun a ↦ (hterm a).left, tsum_le_tsum fun a ↦ (hterm a).right⟩

end MZPolynomials
