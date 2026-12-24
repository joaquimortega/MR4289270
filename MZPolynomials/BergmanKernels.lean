/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZPolynomials.BergmanNorm
import AnalysisToolkit.Complex.LocalEstimates
import AnalysisToolkit.Complex.Polar

/-!
# The Bergman kernels

Section 2.2 of the paper: the reproducing kernels (9) and (10), their comparison on the diagonal
(Lemma 2.2) and near the diagonal (Lemma 2.3).

The reproducing property of `kₙ` is the orthogonality of the monomials. The one of `k` follows on
polynomials by dominated convergence and extends to `A²` by density. Both parts of Lemma 2.2 and
Lemma 2.3 (i) use the closed form (9); Lemma 2.3 (ii) uses the factorization of `zᵏ - wᵏ`.

Differences with the paper: Lemma 2.2 (i) holds for every `n ≥ γ` (see S-01 in `NOTEBOOK.md`);
the proof of Lemma 2.2 (ii) also covers `γ < n < 2γ`; the upper constant `9/4` of Lemma 2.3 (i) is
false (see E-01 in `NOTEBOOK.md` and `lemma2_3_i_upper_printed_false`).
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-! ### The kernels -/

private theorem one_sub_sq_mul_sum {R : Type*} [CommRing R] (u : R) (n : ℕ) :
    (1 - u) ^ 2 * ∑ k ∈ Finset.range (n + 1), ((k : R) + 1) * u ^ k =
      1 + (n + 1) * u ^ (n + 2) - (n + 2) * u ^ (n + 1) := by
  induction n with
  | zero =>
    simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- The closed form (9) of the kernel of `𝒫ₙ`. -/
theorem bergmanKernelN_eq (n : ℕ) {z w : ℂ} (h : z * conj w ≠ 1) :
    bergmanKernelN n z w =
      (1 + (n + 1) * (z * conj w) ^ (n + 2) - (n + 2) * (z * conj w) ^ (n + 1)) /
        (1 - z * conj w) ^ 2 := by
  have h' : (1 - z * conj w) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 h.symm)
  rw [eq_div_iff h', mul_comm, bergmanKernelN, one_sub_sq_mul_sum]

private lemma norm_natCast_add_one (k : ℕ) : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
  exact_mod_cast Complex.norm_natCast (k + 1)

/-- A continuous function is integrable in the unit disc. -/
private lemma integrableOn_unitBall {f : ℂ → ℂ} (hf : Continuous f) : IntegrableOn f (ball 0 1) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
    ball_subset_closedBall

private theorem circleAverage_pow_mul_conj_pow (j k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Real.circleAverage (fun z : ℂ ↦ z ^ j * conj z ^ k) 0 s =
      if j = k then (s : ℂ) ^ (2 * k) else 0 := by
  have hpow (m : ℕ) : Real.circleAverage (fun z : ℂ ↦ z ^ m) 0 s = 0 ^ m :=
    DiffContOnCl.circleAverage (f := fun z : ℂ ↦ z ^ m) (differentiable_pow m).diffContOnCl
  have key (a b : ℕ) (hab : b ≤ a) :
      Real.circleAverage (fun z : ℂ ↦ z ^ a * conj z ^ b) 0 s =
        (s : ℂ) ^ (2 * b) * 0 ^ (a - b) := by
    have h : EqOn (fun z : ℂ ↦ z ^ a * conj z ^ b)
        (fun z ↦ (s : ℂ) ^ (2 * b) • z ^ (a - b)) (sphere 0 |s|) := by
      intro z hz
      rw [mem_sphere_zero_iff_norm, abs_of_nonneg hs] at hz
      have h1 : z * conj z = (s : ℂ) ^ 2 := by rw [Complex.mul_conj', hz]
      have h2 : z ^ a = z ^ (a - b) * z ^ b := by rw [← pow_add, Nat.sub_add_cancel hab]
      simp only [h2, smul_eq_mul, pow_mul, ← h1, mul_pow]
      ring
    rw [Real.circleAverage_congr_sphere h, Real.circleAverage_fun_smul, hpow, smul_eq_mul]
  rcases le_or_gt k j with hkj | hjk
  · rw [key j k hkj]
    rcases hkj.eq_or_lt with rfl | hlt
    · simp
    · rw [ite_eq_right hlt.ne', zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero]
  · have h : (fun z : ℂ ↦ z ^ j * conj z ^ k) =
        fun z ↦ Complex.conjCLE (z ^ k * conj z ^ j) := by
      ext z
      simp [mul_comm]
    have hci : CircleIntegrable (fun z : ℂ ↦ z ^ k * conj z ^ j) 0 s :=
      (Continuous.continuousOn (by fun_prop)).circleIntegrable'
    have := Complex.conjCLE.toContinuousLinearMap.circleAverage_comp_comm hci
    rw [ite_eq_right hjk.ne, h]
    refine this.trans ?_
    rw [key k j hjk.le, zero_pow (Nat.sub_ne_zero_of_lt hjk), mul_zero, map_zero]

private theorem setIntegral_pow_mul_conj_pow (j k : ℕ) :
    ∫ z in ball (0 : ℂ) 1, z ^ j * conj z ^ k =
      if j = k then (Real.pi : ℂ) / (k + 1) else 0 := by
  have hint : IntegrableOn (fun z : ℂ ↦ z ^ j * conj z ^ k) (ball 0 1) :=
    integrableOn_unitBall (by fun_prop)
  rw [AnalysisToolkit.setIntegral_ball_eq_intervalIntegral_circleAverage 0 zero_le_one hint]
  have h : EqOn (fun s : ℝ ↦ (2 * Real.pi * s) •
        Real.circleAverage (fun z : ℂ ↦ z ^ j * conj z ^ k) 0 s)
      (fun s ↦ if j = k then ((2 * Real.pi * s ^ (2 * k + 1) : ℝ) : ℂ) else 0)
      (uIcc 0 1) := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    simp only [circleAverage_pow_mul_conj_pow j k hs.1, smul_ite, smul_zero, Complex.real_smul]
    split
    · push_cast
      ring
    · rfl
  rw [intervalIntegral.integral_congr h]
  split
  · rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul, integral_pow]
    have : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
    push_cast
    have h2 : (2 * (k : ℂ) + 1 + 1) = 2 * (k + 1) := by ring
    rw [one_pow, zero_pow (by omega), sub_zero, h2]
    field_simp
  · exact intervalIntegral.integral_zero

/-- `kₙ` is the reproducing kernel of `𝒫ₙ` in the Bergman space. -/
theorem bergmanKernelN_reproducing {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (w : ℂ) :
    p.eval w = (Real.pi : ℂ)⁻¹ *
      ∫ z in ball (0 : ℂ) 1, p.eval z * conj (bergmanKernelN n z w) := by
  have hev (z : ℂ) : p.eval z = ∑ j ∈ Finset.range (n + 1), p.coeff j * z ^ j :=
    p.eval_eq_sum_range' (Nat.lt_succ_of_le hp) z
  have hker (z : ℂ) : conj (bergmanKernelN n z w) =
      ∑ k ∈ Finset.range (n + 1), ((k : ℂ) + 1) * w ^ k * conj z ^ k := by
    simp only [bergmanKernelN, map_sum, map_mul, map_pow, map_add, map_natCast, map_one,
      Complex.conj_conj, mul_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hint (j k : ℕ) (c : ℂ) :
      IntegrableOn (fun z : ℂ ↦ c * (z ^ j * conj z ^ k)) (ball 0 1) :=
    integrableOn_unitBall (by fun_prop)
  have hprod (z : ℂ) : p.eval z * conj (bergmanKernelN n z w) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        (p.coeff j * (((k : ℂ) + 1) * w ^ k)) * (z ^ j * conj z ^ k) := by
    rw [hev, hker, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum : ∫ z in ball (0 : ℂ) 1, p.eval z * conj (bergmanKernelN n z w) =
      (Real.pi : ℂ) * p.eval w := by
    simp_rw [hprod]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k _, hev,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hint j k _]
    simp_rw [integral_const_mul, setIntegral_pow_mul_conj_pow, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left hj]
    have : (j : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
    field_simp
  rw [hsum, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)]

private theorem hasSum_bergmanKernel {z w : ℂ} (h : ‖z * conj w‖ < 1) :
    HasSum (fun k : ℕ ↦ ((k : ℂ) + 1) * (z * conj w) ^ k) (bergmanKernel z w) := by
  simpa [bergmanKernel] using hasSum_choose_mul_geometric_of_norm_lt_one 1 h

private theorem norm_mul_conj_lt_one {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ‖z * conj w‖ < 1 := by
  rw [norm_mul, Complex.norm_conj]
  exact (mul_le_mul_of_nonneg_right hz.le (norm_nonneg w)).trans_lt (by rwa [one_mul])

/-- `kₙ → k` pointwise in the disc. -/
theorem tendsto_bergmanKernelN {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    Tendsto (fun n ↦ bergmanKernelN n z w) atTop (𝓝 (bergmanKernel z w)) :=
  (hasSum_bergmanKernel (norm_mul_conj_lt_one hz hw)).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)

/-- The reproducing property of `k` on the polynomials, as the limit of the one of `kₙ`. -/
private theorem setIntegral_eval_mul_conj_bergmanKernel (p : ℂ[X]) {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ z in ball (0 : ℂ) 1, p.eval z * conj (bergmanKernel z w) =
      (Real.pi : ℂ) * p.eval w := by
  have hs : Summable fun k : ℕ ↦ ((k : ℝ) + 1) * ‖w‖ ^ k := by
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1
      (r := ‖w‖) (by rwa [norm_norm])).summable
    simpa using h
  have hlim : Tendsto (fun n ↦ ∫ z in ball (0 : ℂ) 1, p.eval z * conj (bergmanKernelN n z w))
      atTop (𝓝 (∫ z in ball (0 : ℂ) 1, p.eval z * conj (bergmanKernel z w))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ ‖p.eval z‖ * ∑' k : ℕ, ((k : ℝ) + 1) * ‖w‖ ^ k) (fun n ↦ ?_) ?_ (fun n ↦ ?_) ?_
    · refine Continuous.aestronglyMeasurable ?_
      unfold bergmanKernelN
      fun_prop
    · exact (integrableOn_unitBall p.continuous).norm.mul_const _
    · refine ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_
      rw [mem_ball_zero_iff] at hz
      rw [norm_mul, Complex.norm_conj]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_sum_le _ _).trans ?_
      refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_)
        (hs.sum_le_tsum (Finset.range (n + 1)) fun k _ ↦ by positivity)
      rw [norm_mul, norm_natCast_add_one, norm_pow, norm_mul, Complex.norm_conj]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) hz.le
    · refine ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_
      rw [mem_ball_zero_iff] at hz
      exact ((Complex.continuous_conj.tendsto _).comp
        (tendsto_bergmanKernelN hz hw)).const_mul _
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop p.natDegree] with n hn
  rw [bergmanKernelN_reproducing hn w,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)]

/-- A holomorphic function with `∫_𝔻 |g|² ≤ π t²` is small at a point and small in `L¹`. -/
private theorem bounds_of_setLIntegral_sq_le {g : ℂ → ℂ} (hgd : DifferentiableOn ℂ g (ball 0 1))
    {t : ℝ} (ht0 : 0 < t)
    (hgL : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖g z‖ ^ 2) ≤
      ENNReal.ofReal (Real.pi * t ^ 2)) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖g w‖ ≤ t / (1 - ‖w‖) ∧ IntegrableOn g (ball 0 1) ∧
      ∫ z in ball (0 : ℂ) 1, ‖g z‖ ≤ Real.pi * t := by
  have hπ := Real.pi_pos
  have hr : 0 < 1 - ‖w‖ := sub_pos.2 hw
  have hgm : AEStronglyMeasurable g (volume.restrict (ball (0 : ℂ) 1)) :=
    hgd.continuousOn.aestronglyMeasurable measurableSet_ball
  have hgsq : IntegrableOn (fun z ↦ ‖g z‖ ^ 2) (ball 0 1) := by
    refine ⟨hgm.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z ↦ by positivity)]
    exact hgL.trans_lt ENNReal.ofReal_lt_top
  have hgsqle : ∫ z in ball (0 : ℂ) 1, ‖g z‖ ^ 2 ≤ Real.pi * t ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal hgsq (.of_forall fun z ↦ by positivity)]
    exact hgL
  -- the value at `w`
  have hval : ‖g w‖ ≤ t / (1 - ‖w‖) := by
    have hsub : ball w (1 - ‖w‖) ⊆ ball (0 : ℂ) 1 :=
      ball_subset_ball' (by rw [dist_zero_right]; linarith)
    have h := (AnalysisToolkit.ofReal_pi_mul_sq_mul_norm_sq_le_setLIntegral_ball hr
      (hgd.mono hsub)).trans ((lintegral_mono_set hsub).trans hgL)
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity), mul_assoc,
      mul_le_mul_iff_right₀ hπ, ← mul_pow] at h
    rw [le_div_iff₀ hr, mul_comm]
    exact (sq_le_sq₀ (by positivity) ht0.le).1 h
  -- the integral
  have h1i : IntegrableOn (fun _ : ℂ ↦ t / 2) (ball 0 1) :=
    integrableOn_const measure_ball_lt_top.ne
  have h2i : IntegrableOn (fun z ↦ ‖g z‖ ^ 2 / (2 * t)) (ball 0 1) := hgsq.div_const _
  have hgle (z : ℂ) : ‖g z‖ ≤ t / 2 + ‖g z‖ ^ 2 / (2 * t) := by
    rw [div_add_div _ _ two_ne_zero (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖g z‖ - t)]
  have hgi : IntegrableOn g (ball 0 1) :=
    (h1i.add h2i).mono' hgm (.of_forall hgle)
  have hg1 : ∫ z in ball (0 : ℂ) 1, ‖g z‖ ≤ Real.pi * t := by
    refine (integral_mono hgi.norm (h1i.add h2i) hgle).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add h1i h2i, setIntegral_const, integral_div, Measure.real,
      Complex.volume_ball]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.coe_toReal, NNReal.coe_real_pi,
      smul_eq_mul]
    have h : (∫ z in ball (0 : ℂ) 1, ‖g z‖ ^ 2) / (2 * t) ≤ Real.pi * t / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  exact ⟨hval, hgi, hg1⟩

private lemma norm_bergmanKernel_le {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ‖bergmanKernel z w‖ ≤ ((1 - ‖w‖) ^ 2)⁻¹ := by
  have : 0 < 1 - ‖w‖ := sub_pos.2 hw
  have h1 : 1 - ‖w‖ ≤ ‖1 - z * conj w‖ := by
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_one, norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg w]
  rw [bergmanKernel, norm_div, norm_one, norm_pow, one_div]
  gcongr

/-- The defect in the reproducing formula of `k` for a holomorphic `g` with `∫_𝔻 |g|² ≤ π t²`
is at most a multiple of `t`. -/
private lemma norm_reproducing_defect_le {g : ℂ → ℂ} (hgd : DifferentiableOn ℂ g (ball 0 1))
    {t : ℝ} (ht0 : 0 < t)
    (hgL : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖g z‖ ^ 2) ≤
      ENNReal.ofReal (Real.pi * t ^ 2)) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖g w - (Real.pi : ℂ)⁻¹ * ∫ z in ball (0 : ℂ) 1, g z * conj (bergmanKernel z w)‖ ≤
      t * (1 / (1 - ‖w‖) + ((1 - ‖w‖) ^ 2)⁻¹) := by
  have hπ := Real.pi_pos
  set M : ℝ := ((1 - ‖w‖) ^ 2)⁻¹
  obtain ⟨hval, hgi, hg1⟩ := bounds_of_setLIntegral_sq_le hgd ht0 hgL hw
  have hI : ‖∫ z in ball (0 : ℂ) 1, g z * conj (bergmanKernel z w)‖ ≤ Real.pi * t * M := by
    refine (norm_integral_le_of_norm_le (hgi.norm.mul_const M)
      (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_)).trans ?_
    · rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (norm_bergmanKernel_le (mem_ball_zero_iff.1 hz) hw)
        (norm_nonneg _)
    · rw [integral_mul_const]
      gcongr
  have h2 : ‖(Real.pi : ℂ)⁻¹ * ∫ z in ball (0 : ℂ) 1, g z * conj (bergmanKernel z w)‖ ≤
      t * M := by
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg hπ.le, inv_mul_le_iff₀ hπ, ← mul_assoc]
    exact hI
  refine (norm_sub_le _ _).trans ((add_le_add hval h2).trans_eq ?_)
  ring

/-- `k` is the reproducing kernel of the Bergman space. -/
theorem bergmanKernel_reproducing {f : ℂ → ℂ} (hf : MemBergman f) {w : ℂ} (hw : ‖w‖ < 1) :
    f w = (Real.pi : ℂ)⁻¹ * ∫ z in ball (0 : ℂ) 1, f z * conj (bergmanKernel z w) := by
  have hπ := Real.pi_pos
  set M : ℝ := ((1 - ‖w‖) ^ 2)⁻¹
  have : 0 < 1 - ‖w‖ := sub_pos.2 hw
  have hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖conj (bergmanKernel z w)‖ ≤ M := fun z hz ↦ by
    rw [Complex.norm_conj]
    exact norm_bergmanKernel_le (mem_ball_zero_iff.1 hz) hw
  have hKm : AEStronglyMeasurable (fun z ↦ conj (bergmanKernel z w))
      (volume.restrict (ball (0 : ℂ) 1)) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold bergmanKernel
    fun_prop
  refine eq_of_forall_dist_le fun δ hδ ↦ ?_
  set t : ℝ := δ / (1 / (1 - ‖w‖) + M)
  have ht0 : 0 < t := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_bergmanSq_sub_lt hf (pow_pos ht0 2)
  set g : ℂ → ℂ := fun z ↦ f z - p.eval z with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    hf.differentiableOn.sub p.differentiable.differentiableOn
  have hgL : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖g z‖ ^ 2) ≤
      ENNReal.ofReal (Real.pi * t ^ 2) := by
    have h0 : ENNReal.ofReal Real.pi ≠ 0 := (ENNReal.ofReal_pos.2 hπ).ne'
    have h := mul_le_mul_right hp.le (ENNReal.ofReal Real.pi)
    rw [bergmanSq, ENNReal.mul_inv_cancel_left h0 ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul hπ.le] at h
    simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h
  have hgi : IntegrableOn g (ball 0 1) := (bounds_of_setLIntegral_sq_le hgd ht0 hgL hw).2.1
  have hgK : IntegrableOn (fun z ↦ g z * conj (bergmanKernel z w)) (ball 0 1) :=
    hgi.mul_bdd hKm (ae_restrict_of_forall_mem measurableSet_ball hbound)
  have hpK : IntegrableOn (fun z ↦ p.eval z * conj (bergmanKernel z w)) (ball 0 1) :=
    (integrableOn_unitBall p.continuous).mul_bdd hKm
      (ae_restrict_of_forall_mem measurableSet_ball hbound)
  have hsplit : ∫ z in ball (0 : ℂ) 1, f z * conj (bergmanKernel z w) =
      (∫ z in ball (0 : ℂ) 1, g z * conj (bergmanKernel z w)) +
        (Real.pi : ℂ) * p.eval w := by
    rw [← setIntegral_eval_mul_conj_bergmanKernel p hw, ← integral_add hgK hpK]
    exact integral_congr_ae (.of_forall fun z ↦ by simp only [hg]; ring)
  have hfw : f w = g w + p.eval w := by simp [hg]
  rw [dist_eq_norm, hsplit, hfw, mul_add,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hπ.ne'), add_sub_add_right_eq_sub]
  refine (norm_reproducing_defect_le hgd ht0 hgL hw).trans_eq ?_
  exact div_mul_cancel₀ δ (by positivity)

private theorem bergmanKernelN_self (n : ℕ) (z : ℂ) :
    bergmanKernelN n z z =
      ((∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * ‖z‖ ^ (2 * k) : ℝ) : ℂ) := by
  simp [bergmanKernelN, Complex.mul_conj', pow_mul]

/-- The kernel of `𝒫ₙ` on the diagonal, as a real sum. -/
theorem norm_bergmanKernelN_self (n : ℕ) (z : ℂ) :
    ‖bergmanKernelN n z z‖ = ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * ‖z‖ ^ (2 * k) := by
  rw [bergmanKernelN_self, Complex.norm_of_nonneg
    (Finset.sum_nonneg fun k _ ↦ by positivity)]

/-- The kernel of `𝒫ₙ` is at least `1` on the diagonal. -/
theorem one_le_norm_bergmanKernelN_self (n : ℕ) (z : ℂ) : 1 ≤ ‖bergmanKernelN n z z‖ := by
  rw [norm_bergmanKernelN_self]
  refine le_trans (by simp) (Finset.single_le_sum (fun k _ ↦ by positivity)
    (Finset.mem_range.2 n.succ_pos))

/-- The kernel of `𝒫ₙ` is positive on the diagonal. -/
theorem norm_bergmanKernelN_self_pos (n : ℕ) (z : ℂ) : 0 < ‖bergmanKernelN n z z‖ :=
  one_pos.trans_le (one_le_norm_bergmanKernelN_self n z)

/-- In the closed unit disc the kernel of `𝒫ₙ` is at most `(n+1)(n+2)/2`. -/
theorem norm_bergmanKernelN_self_le (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖bergmanKernelN n z z‖ ≤ (n + 1) * (n + 2) / 2 := by
  rw [norm_bergmanKernelN_self]
  refine le_trans (Finset.sum_le_sum (g := fun k : ℕ ↦ (k : ℝ) + 1) fun k _ ↦
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hz)) (le_of_eq ?_)
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The Bergman kernel on the diagonal. -/
theorem norm_bergmanKernel_self (z : ℂ) :
    ‖bergmanKernel z z‖ = 1 / (1 - ‖z‖ ^ 2) ^ 2 := by
  have h : (1 : ℂ) - (‖z‖ : ℂ) ^ 2 = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [bergmanKernel, Complex.mul_conj', h, norm_div, norm_one, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- `kₙ(z, z) ≤ k(z, z)` in the disc. -/
theorem norm_bergmanKernelN_self_le_bergmanKernel (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖bergmanKernelN n z z‖ ≤ ‖bergmanKernel z z‖ := by
  have hr1 : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
  have h := one_sub_sq_mul_sum (‖z‖ ^ 2) n
  simp only [← pow_mul] at h
  rw [norm_bergmanKernelN_self, norm_bergmanKernel_self,
    le_div_iff₀' (pow_pos (sub_pos.2 hr1) 2), h]
  have h1 : ‖z‖ ^ (2 * (n + 2)) ≤ ‖z‖ ^ (2 * (n + 1)) :=
    pow_le_pow_of_le_one (norm_nonneg _) hz.le (by omega)
  have h2 : (0 : ℝ) ≤ ‖z‖ ^ (2 * (n + 1)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ n + 1)]

/-- The normalized kernel is a polynomial of degree at most `n`. -/
theorem exists_polynomial_eq_normKernelN (n : ℕ) (w : ℂ) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z, p.eval z = normKernelN n z w := by
  refine ⟨∑ k ∈ Finset.range (n + 1),
    C (((k : ℂ) + 1) * conj w ^ k / (√‖bergmanKernelN n w w‖ : ℝ)) * X ^ k, ?_, fun z ↦ ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun k hk ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range_succ_iff.1 hk)
  · rw [normKernelN, eval_finsetSum]
    generalize (√‖bergmanKernelN n w w‖ : ℝ) = s
    rw [bergmanKernelN, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eval_C_mul, eval_X_pow]
    ring

private theorem bergmanSq_of_hasSum_ofReal {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k ↦ a k * z ^ k) (f z)) :
    bergmanSq f = ∑' k : ℕ, ENNReal.ofReal (‖a k‖ ^ 2 / ((k : ℝ) + 1)) := by
  rw [bergmanSq_of_hasSum hf]
  refine tsum_congr fun k ↦ ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_natCast,
    ENNReal.ofReal_one]

private theorem norm_coeff_bergmanKernel (k : ℕ) (w : ℂ) :
    ‖((k : ℂ) + 1) * conj w ^ k‖ = ((k : ℝ) + 1) * ‖w‖ ^ k := by
  rw [norm_mul, norm_natCast_add_one, norm_pow, Complex.norm_conj]

/-- The normalized kernel has norm `1`. -/
theorem bergmanSq_normKernelN (n : ℕ) (w : ℂ) : bergmanSq (fun z ↦ normKernelN n z w) = 1 := by
  set K : ℝ := ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * ‖w‖ ^ (2 * k) with hK
  have hKn : ‖bergmanKernelN n w w‖ = K := norm_bergmanKernelN_self n w
  have hK1 : 1 ≤ K := hKn ▸ one_le_norm_bergmanKernelN_self n w
  set a : ℕ → ℂ := fun k ↦ if k ∈ Finset.range (n + 1) then
    ((k : ℂ) + 1) * conj w ^ k / (√K : ℝ) else 0 with ha
  have hsum (z : ℂ) : HasSum (fun k ↦ a k * z ^ k) (normKernelN n z w) := by
    have h : normKernelN n z w = ∑ k ∈ Finset.range (n + 1), a k * z ^ k := by
      rw [normKernelN, hKn, bergmanKernelN, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [ha, ite_eq_left hk]
      ring
    rw [h]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by simp only [ha, ite_eq_right hk, zero_mul]
  rw [bergmanSq_of_hasSum_ofReal fun z _ ↦ hsum z,
    tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
      simp only [ha, ite_eq_right hk, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div, ENNReal.ofReal_zero],
    ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity, ← ENNReal.ofReal_one]
  congr 1
  have h : ∀ k ∈ Finset.range (n + 1),
      ‖a k‖ ^ 2 / ((k : ℝ) + 1) = ((k : ℝ) + 1) * ‖w‖ ^ (2 * k) / K := by
    intro k hk
    simp only [ha, ite_eq_left hk]
    rw [norm_div, norm_coeff_bergmanKernel, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (by positivity), mul_pow, ← pow_mul, mul_comm k 2]
    field_simp
  rw [Finset.sum_congr rfl h, ← Finset.sum_div, ← hK, div_self (by positivity)]

/-- The normalized kernel of the whole space has norm `1`. -/
theorem bergmanSq_bergmanKernel {w : ℂ} (hw : ‖w‖ < 1) :
    MemBergman (fun z ↦ (1 - ‖w‖ ^ 2 : ℝ) * bergmanKernel z w) ∧
      bergmanSq (fun z ↦ (1 - ‖w‖ ^ 2 : ℝ) * bergmanKernel z w) = 1 := by
  set r : ℝ := ‖w‖ ^ 2 with hr
  have hr1 : r < 1 := pow_lt_one₀ (norm_nonneg _) hw two_ne_zero
  have hr0 : 0 ≤ r := by positivity
  have hc : 0 < 1 - r := sub_pos.2 hr1
  have hsum (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      HasSum (fun k : ℕ ↦ (((1 - r : ℝ) : ℂ) * (((k : ℂ) + 1) * conj w ^ k)) * z ^ k)
        (((1 - r : ℝ) : ℂ) * bergmanKernel z w) := by
    rw [mem_ball_zero_iff] at hz
    have h := (hasSum_bergmanKernel (norm_mul_conj_lt_one hz hw)).mul_left ((1 - r : ℝ) : ℂ)
    exact h.congr_fun fun k ↦ by rw [mul_pow]; ring
  have hgeo : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * r ^ k) (1 / (1 - r) ^ 2) := by
    simpa using hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1
      (r := r) (by rwa [Real.norm_of_nonneg hr0])
  have hgeo' : HasSum (fun k : ℕ ↦ (1 - r) ^ 2 * (((k : ℝ) + 1) * r ^ k)) 1 := by
    have h := hgeo.mul_left ((1 - r) ^ 2)
    rwa [mul_one_div_cancel (pow_ne_zero 2 hc.ne')] at h
  have h1 : bergmanSq (fun z ↦ ((1 - r : ℝ) : ℂ) * bergmanKernel z w) = 1 := by
    rw [bergmanSq_of_hasSum_ofReal hsum]
    refine Eq.trans ?_ ((congrArg ENNReal.ofReal hgeo'.tsum_eq).trans ENNReal.ofReal_one)
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hgeo'.summable]
    refine tsum_congr fun k ↦ congrArg _ ?_
    rw [norm_mul, norm_coeff_bergmanKernel, Complex.norm_of_nonneg hc.le, hr, ← pow_mul,
      mul_comm 2 k, pow_mul]
    field_simp
  refine ⟨⟨fun z hz ↦ ?_, h1 ▸ ENNReal.one_lt_top⟩, h1⟩
  rw [mem_ball_zero_iff] at hz
  have h2 : (1 - z * conj w) ^ 2 ≠ 0 := by
    refine pow_ne_zero _ (sub_ne_zero.2 fun h ↦ ?_)
    have := norm_mul_conj_lt_one hz hw
    rw [← h, norm_one] at this
    exact lt_irrefl _ this
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold bergmanKernel
  fun_prop (disch := exact h2)

/-- The pointwise estimate `|p(w)|² ≤ kₙ(w, w) ‖p‖²`. -/
theorem enorm_eval_sq_le {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (w : ℂ) :
    ‖p.eval w‖ₑ ^ 2 ≤ ‖bergmanKernelN n w w‖ₑ * bergmanSq fun z ↦ p.eval z := by
  have hnorm : ‖p.eval w‖ ≤ ∑ k ∈ Finset.range (n + 1), ‖p.coeff k‖ * ‖w‖ ^ k := by
    rw [p.eval_eq_sum_range' (Nat.lt_succ_of_le hp) w]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
      rw [norm_mul, norm_pow])
  have hCS : (∑ k ∈ Finset.range (n + 1), ‖p.coeff k‖ * ‖w‖ ^ k) ^ 2 ≤
      (∑ k ∈ Finset.range (n + 1), ‖p.coeff k‖ ^ 2 / ((k : ℝ) + 1)) *
        ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * ‖w‖ ^ (2 * k) := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun k _ ↦ by positivity)
      (fun k _ ↦ by positivity) fun k _ ↦ le_of_eq ?_
    rw [mul_pow, ← pow_mul, mul_comm k 2]
    field_simp
  rw [bergmanSq_eval_of_le p hp, ← ofReal_norm, ← ofReal_norm (bergmanKernelN n w w),
    norm_bergmanKernelN_self, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun k _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_comm]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hCS

/-! ### Lemma 2.2 -/

/-- The constant `c_γ = 1 - e^{-2γ} (1 + 2γ)` of Lemma 2.2 is positive. -/
theorem kernelConst_pos {γ : ℝ} (hγ : 0 < γ) : 0 < 1 - Real.exp (-(2 * γ)) * (1 + 2 * γ) := by
  have h : 1 + 2 * γ < Real.exp (2 * γ) := by
    rw [add_comm]
    exact Real.add_one_lt_exp (by positivity)
  have h' := mul_lt_mul_of_pos_left h (Real.exp_pos (-(2 * γ)))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h'
  linarith

private theorem monotoneOn_kernelTail (n : ℕ) :
    MonotoneOn (fun s : ℝ ↦ (n + 2) * s ^ (n + 1) - (n + 1) * s ^ (n + 2)) (Icc 0 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (f' := fun s ↦ (n + 1) * (n + 2) * s ^ n * (1 - s))
    (Continuous.continuousOn (by fun_prop)) (fun s _ ↦ ?_) (fun s hs ↦ ?_)
  · refine HasDerivAt.hasDerivWithinAt ?_
    refine (((hasDerivAt_pow (n + 1) s).const_mul ((n : ℝ) + 2)).sub
      ((hasDerivAt_pow (n + 2) s).const_mul ((n : ℝ) + 1))).congr_deriv ?_
    rw [show n + 1 - 1 = n by omega, show n + 2 - 1 = n + 1 by omega]
    push_cast
    ring
  · rw [interior_Icc] at hs
    have h1 : (0 : ℝ) ≤ 1 - s := by linarith [hs.2]
    have h2 : (0 : ℝ) ≤ s := hs.1.le
    positivity

/-- The estimate of the tail `q(1 - γ/n)` in (13), for every `n ≥ γ`. -/
private lemma kernelTail_le {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hγn : γ ≤ n) :
    (n + 2) * ((1 - γ / n) ^ 2) ^ (n + 1) - (n + 1) * ((1 - γ / n) ^ 2) ^ (n + 2) ≤
      Real.exp (-(2 * γ)) * (1 + 2 * γ) := by
  have hn0 : (0 : ℝ) < n := hγ.trans_le hγn
  set x : ℝ := γ / n with hx
  have hx0 : 0 < x := div_pos hγ hn0
  have hx1 : x ≤ 1 := (div_le_one hn0).2 hγn
  have e : (n + 2) * ((1 - x) ^ 2) ^ (n + 1) - (n + 1) * ((1 - x) ^ 2) ^ (n + 2) =
      ((1 - x) ^ n) ^ 2 * ((1 - x) ^ 2 * (n + 2 - (n + 1) * (1 - x) ^ 2)) := by
    generalize 1 - x = y
    simp only [← pow_mul]
    ring
  have h1 : ((1 - x) ^ n) ^ 2 ≤ Real.exp (-(2 * γ)) := by
    have h := pow_le_pow_left₀ (pow_nonneg (sub_nonneg.2 hx1) n)
      (Real.one_sub_div_pow_le_exp_neg hγn) 2
    rw [← Real.exp_natCast_mul] at h
    simpa [hx] using h
  have hnx : (n : ℝ) * x = γ := by rw [hx]; field_simp
  have h2 : (1 - x) ^ 2 * (n + 2 - (n + 1) * (1 - x) ^ 2) ≤ 1 + 2 * γ := by
    have e2 : (1 - x) ^ 2 * (n + 2 - (n + 1) * (1 - x) ^ 2) =
        (1 - x) ^ 2 * (2 - (1 - x) ^ 2) + (1 - x) ^ 2 * (γ * (2 - x)) := by
      rw [← hnx]; ring
    have h3 : (1 - x) ^ 2 * (2 - (1 - x) ^ 2) ≤ 1 := by
      nlinarith [sq_nonneg ((1 - x) ^ 2 - 1)]
    have h4 : (1 - x) ^ 2 * (γ * (2 - x)) ≤ 1 * (2 * γ) := by
      refine mul_le_mul (pow_le_one₀ (by linarith) (by linarith)) ?_
        (mul_nonneg hγ.le (by linarith)) zero_le_one
      nlinarith
    linarith
  have h5 : 0 ≤ (1 - x) ^ 2 * (n + 2 - (n + 1) * (1 - x) ^ 2) := by
    refine mul_nonneg (sq_nonneg _) ?_
    have : (1 - x) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith
  rw [e]
  exact mul_le_mul h1 h2 h5 (Real.exp_pos _).le

/-- **Lemma 2.2 (i)**: in the bulk the kernel of `𝒫ₙ` is comparable with the kernel of the whole
space. The paper asks for `n ≥ n_γ`; this is not needed. -/
theorem lemma2_2_i {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ 1 - γ / n) :
    (1 - Real.exp (-(2 * γ)) * (1 + 2 * γ)) * ‖bergmanKernel z z‖ ≤ ‖bergmanKernelN n z z‖ ∧
      ‖bergmanKernelN n z z‖ ≤ ‖bergmanKernel z z‖ ∧
      ‖bergmanKernel z z‖ = 1 / (1 - ‖z‖ ^ 2) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set x : ℝ := γ / n with hx
  have hx0 : 0 < x := div_pos hγ hn0
  have hz1 : ‖z‖ < 1 := by linarith
  have hx1 : x ≤ 1 := by linarith [norm_nonneg z]
  have hγn : γ ≤ n := by rwa [hx, div_le_one hn0] at hx1
  refine ⟨?_, norm_bergmanKernelN_self_le_bergmanKernel n hz1, norm_bergmanKernel_self z⟩
  have hr1 : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hz1 two_ne_zero
  have hmono : (n + 2) * (‖z‖ ^ 2) ^ (n + 1) - (n + 1) * (‖z‖ ^ 2) ^ (n + 2) ≤
      (n + 2) * ((1 - x) ^ 2) ^ (n + 1) - (n + 1) * ((1 - x) ^ 2) ^ (n + 2) :=
    monotoneOn_kernelTail n ⟨by positivity, hr1.le⟩
      ⟨by positivity, pow_le_one₀ (by linarith) (by linarith)⟩
      (pow_le_pow_left₀ (norm_nonneg _) hz 2)
  have htail : (n + 2) * ((1 - x) ^ 2) ^ (n + 1) - (n + 1) * ((1 - x) ^ 2) ^ (n + 2) ≤
      Real.exp (-(2 * γ)) * (1 + 2 * γ) := kernelTail_le hγ hγn
  have h := one_sub_sq_mul_sum (‖z‖ ^ 2) n
  simp only [← pow_mul (‖z‖) 2] at h hmono
  rw [norm_bergmanKernelN_self, norm_bergmanKernel_self, mul_one_div,
    div_le_iff₀' (pow_pos (sub_pos.2 hr1) 2), h]
  linarith

/-- The lower bound of Lemma 2.2 (ii) for all `n > γ`. -/
theorem lemma2_2_ii_lower {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : γ < n) {z : ℂ}
    (hz : z ∈ annulus γ n) :
    Real.exp (-(4 * γ)) / 4 * n ^ 2 ≤ ‖bergmanKernelN n z z‖ := by
  have hn0 : (0 : ℝ) < n := hγ.trans hn
  have hx : 0 ≤ 1 - γ / n := sub_nonneg.2 ((div_le_one hn0).2 hn.le)
  rcases le_or_gt (2 * γ) n with h2 | h2
  swap
  · refine le_trans ?_ (one_le_norm_bergmanKernelN_self n z)
    have h3 : γ ≤ Real.exp (2 * γ) := by
      linarith [Real.add_one_le_exp (2 * γ)]
    have h4 : (n : ℝ) ^ 2 ≤ 4 * Real.exp (2 * γ) ^ 2 := by
      have h := pow_le_pow_left₀ hn0.le (show (n : ℝ) ≤ 2 * Real.exp (2 * γ) by linarith) 2
      linarith [h, mul_pow (2 : ℝ) (Real.exp (2 * γ)) 2]
    have h5 : Real.exp (-(4 * γ)) * Real.exp (2 * γ) ^ 2 = 1 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_zero]
      congr 1
      push_cast
      ring
    nlinarith [mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-(4 * γ))).le]
  have hpow : Real.exp (-(4 * γ)) ≤ ‖z‖ ^ (2 * n) :=
    (exp_neg_four_mul_le_pow hγ.le h2).trans (pow_le_pow_left₀ hx hz.1 _)
  have hterm : ∀ k ∈ Finset.Ico ((n + 1) / 2) (n + 1),
      (n : ℝ) / 2 * Real.exp (-(4 * γ)) ≤ ((k : ℝ) + 1) * ‖z‖ ^ (2 * k) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have h1 : (n : ℝ) ≤ 2 * k := by exact_mod_cast (show n ≤ 2 * k by omega)
    refine mul_le_mul (by linarith) (hpow.trans ?_) (Real.exp_pos _).le (by positivity)
    exact pow_le_pow_of_le_one (norm_nonneg _) hz.2.le (by omega)
  have hcard : ((n : ℝ) + 1) / 2 ≤ (Finset.Ico ((n + 1) / 2) (n + 1)).card := by
    rw [Nat.card_Ico, div_le_iff₀ two_pos]
    exact_mod_cast (show n + 1 ≤ (n + 1 - (n + 1) / 2) * 2 by omega)
  rw [norm_bergmanKernelN_self]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (show Finset.Ico ((n + 1) / 2) (n + 1) ⊆ Finset.range (n + 1) by
      rw [Finset.range_eq_Ico]; exact Finset.Ico_subset_Ico_left (Nat.zero_le _))
    fun k _ _ ↦ by positivity)
  refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ _ hterm)
  rw [nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (by positivity))
  have h := mul_nonneg hn0.le (Real.exp_pos (-(4 * γ))).le
  nlinarith

/-- **Lemma 2.2 (ii)**: in the annulus the kernel of `𝒫ₙ` is comparable with `n²`. -/
theorem lemma2_2_ii {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : max γ 3 < n) {z : ℂ}
    (hz : z ∈ annulus γ n) :
    Real.exp (-(4 * γ)) / 4 * n ^ 2 ≤ ‖bergmanKernelN n z z‖ ∧ ‖bergmanKernelN n z z‖ ≤ n ^ 2 := by
  have hγn : γ < n := (le_max_left _ _).trans_lt hn
  have h3 : 3 < n := by exact_mod_cast (le_max_right γ 3).trans_lt hn
  refine ⟨lemma2_2_ii_lower hγ hγn hz, (norm_bergmanKernelN_self_le n hz.2.le).trans ?_⟩
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast h3
  nlinarith

/-! ### Lemma 2.3 -/

private theorem monotoneOn_pow_mul_one_sub_sq {N : ℕ} (hN : 1 ≤ N) {t₀ : ℝ}
    (ht₀ : t₀ ^ 2 * (N + 2) ≤ N) :
    MonotoneOn (fun t : ℝ ↦ t ^ N - t ^ (N + 2)) (Icc 0 t₀) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₀)
    (f' := fun t ↦ t ^ (N - 1) * (N - t ^ 2 * (N + 2)))
    (Continuous.continuousOn (by fun_prop)) (fun t _ ↦ ?_) (fun t ht ↦ ?_)
  · refine HasDerivAt.hasDerivWithinAt ?_
    refine ((hasDerivAt_pow N t).sub (hasDerivAt_pow (N + 2) t)).congr_deriv ?_
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
    rw [show M + 1 + 2 - 1 = M + 2 by omega, show M + 1 - 1 = M by omega]
    push_cast
    ring
  · rw [interior_Icc] at ht
    refine mul_nonneg (pow_nonneg ht.1.le _) (sub_nonneg.2 (le_trans ?_ ht₀))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1.le ht.2.le 2) (by positivity)

/-- The estimate (15) of the error term in the numerator of (9). -/
private theorem kernelError_le {γ t : ℝ} (hγ : 1 ≤ γ) {N : ℕ} (hN : γ < N) (ht : 0 ≤ t)
    (htγ : t ≤ 1 - γ / N) :
    t ^ N * (N * (3 * (1 - t ^ 2) / 2) + 1) ≤ (3 * γ + 1) * Real.exp (-γ) := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : 1 ≤ N := by exact_mod_cast hN0
  set t₀ : ℝ := 1 - γ / N with ht₀
  have ht₀0 : 0 ≤ t₀ := ht.trans htγ
  have hNt : (N : ℝ) * t₀ = N - γ := by rw [ht₀]; field_simp
  have hcond : t₀ ^ 2 * (N + 2) ≤ N := by
    have h2 : (N : ℝ) * t₀ ≤ N - 1 := by rw [hNt]; linarith
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have h4 := pow_le_pow_left₀ (mul_nonneg hN0.le ht₀0) h2 2
    have h5 : (N : ℝ) ^ 2 * (t₀ ^ 2 * (N + 2)) ≤ (N : ℝ) ^ 2 * N := by
      nlinarith [mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ N + 2 by positivity)]
    exact le_of_mul_le_mul_left h5 (by positivity)
  have hmono : t ^ N - t ^ (N + 2) ≤ t₀ ^ N - t₀ ^ (N + 2) :=
    monotoneOn_pow_mul_one_sub_sq hN1 hcond ⟨ht, htγ⟩ ⟨ht₀0, le_rfl⟩ htγ
  have hpt : t ^ N ≤ t₀ ^ N := pow_le_pow_left₀ ht htγ N
  have hexp : t₀ ^ N ≤ Real.exp (-γ) := Real.one_sub_div_pow_le_exp_neg hN.le
  have hsq : (N : ℝ) * (1 - t₀ ^ 2) ≤ 2 * γ := by
    have : (N : ℝ) * (1 - t₀) = γ := by linear_combination -hNt
    have h1 : t₀ ≤ 1 := by
      rw [ht₀]
      linarith [div_nonneg (zero_le_one.trans hγ) hN0.le]
    nlinarith
  have h1 : (N : ℝ) * (t₀ ^ N - t₀ ^ (N + 2)) ≤ 2 * γ * Real.exp (-γ) := by
    have e : (N : ℝ) * (t₀ ^ N - t₀ ^ (N + 2)) = (N * (1 - t₀ ^ 2)) * t₀ ^ N := by ring
    rw [e]
    exact mul_le_mul hsq hexp (pow_nonneg ht₀0 _) (by linarith)
  have e : t ^ N * (N * (3 * (1 - t ^ 2) / 2) + 1) =
      3 / 2 * (N * (t ^ N - t ^ (N + 2))) + t ^ N := by ring
  rw [e]
  have h2 := mul_le_mul_of_nonneg_left hmono hN0.le
  linarith

/-- The estimate (14): for `|z - w| < (1 - |w|²)/2` the point `z` is in the disc and
`|1 - z w̄|` is comparable with `1 - |w|²`. -/
private lemma norm_one_sub_mul_conj_of_mem_ball {w z : ℂ} (hw : ‖w‖ < 1)
    (hz : z ∈ ball w ((1 - ‖w‖ ^ 2) / 2)) :
    ‖z‖ < 1 ∧ (1 - ‖w‖ ^ 2) / 2 ≤ ‖1 - z * conj w‖ ∧
      ‖1 - z * conj w‖ ≤ 3 * (1 - ‖w‖ ^ 2) / 2 := by
  set s : ℝ := 1 - ‖w‖ ^ 2 with hs
  have hs0 : 0 < s := sub_pos.2 (pow_lt_one₀ (norm_nonneg _) hw two_ne_zero)
  rw [mem_ball_iff_norm] at hz
  have hz1 : ‖z‖ < 1 := by
    have h := norm_le_norm_add_norm_sub' z w
    nlinarith [sq_nonneg (1 - ‖w‖)]
  set u : ℂ := z * conj w with hu
  have hdiff : ‖(1 - u) - (s : ℂ)‖ ≤ s / 2 := by
    have e : (1 - u) - (s : ℂ) = conj w * (w - z) := by
      rw [hs, hu]
      push_cast
      rw [← Complex.mul_conj']
      ring
    rw [e, norm_mul, Complex.norm_conj, norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw.le).trans hz.le
  have hsn : ‖(s : ℂ)‖ = s := Complex.norm_of_nonneg hs0.le
  refine ⟨hz1, ?_, ?_⟩
  · have h := norm_le_norm_add_norm_sub' (s : ℂ) (1 - u)
    rw [hsn, norm_sub_rev (s : ℂ)] at h
    linarith
  · have h := norm_le_norm_add_norm_sub' (1 - u) (s : ℂ)
    rw [hsn] at h
    linarith

/-- The kernel `kₙ(z, w)` near the diagonal, when the error term (15) is at most `η`. -/
private theorem norm_bergmanKernelN_near {n : ℕ} {w z : ℂ} (hw : ‖w‖ < 1)
    (hz : z ∈ ball w ((1 - ‖w‖ ^ 2) / 2)) {η : ℝ}
    (hη : ‖w‖ ^ (n + 1) * ((n + 1 : ℕ) * (3 * (1 - ‖w‖ ^ 2) / 2) + 1) ≤ η) :
    4 / 9 * (1 - η) / (1 - ‖w‖ ^ 2) ^ 2 ≤ ‖bergmanKernelN n z w‖ ∧
      ‖bergmanKernelN n z w‖ ≤ 4 * (1 + η) / (1 - ‖w‖ ^ 2) ^ 2 := by
  set s : ℝ := 1 - ‖w‖ ^ 2 with hs
  have hs0 : 0 < s := sub_pos.2 (pow_lt_one₀ (norm_nonneg _) hw two_ne_zero)
  obtain ⟨hz1, hlo, hhi⟩ := norm_one_sub_mul_conj_of_mem_ball hw hz
  rw [← hs] at hlo hhi
  set u : ℂ := z * conj w with hu
  have hu1 : u ≠ 1 := by
    intro h
    have := norm_mul_conj_lt_one hz1 hw
    rw [← hu, h, norm_one] at this
    exact lt_irrefl _ this
  set E : ℂ := u ^ (n + 1) * ((n + 1 : ℕ) * (1 - u) + 1) with hE
  have hEle : ‖E‖ ≤ η := by
    refine le_trans ?_ hη
    rw [hE, norm_mul, norm_pow]
    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ?_ _) ?_ (norm_nonneg _) (by positivity)
    · rw [hu, norm_mul, Complex.norm_conj]
      exact mul_le_of_le_one_left (norm_nonneg _) hz1.le
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, norm_one]
      gcongr
  have hnum : bergmanKernelN n z w = (1 - E) / (1 - u) ^ 2 := by
    rw [bergmanKernelN_eq n hu1, ← hu, hE]
    push_cast
    ring
  have hlo' : 1 - η ≤ ‖1 - E‖ := by
    have h := norm_sub_norm_le (1 : ℂ) E
    rw [norm_one] at h
    linarith
  have hhi' : ‖1 - E‖ ≤ 1 + η := by
    have h := norm_sub_le (1 : ℂ) E
    rw [norm_one] at h
    linarith
  have hpos : 0 < ‖1 - u‖ := (half_pos hs0).trans_le hlo
  rw [hnum, norm_div, norm_pow]
  constructor
  · have e : 4 / 9 * (1 - η) / s ^ 2 = (1 - η) / (3 * s / 2) ^ 2 := by
      field_simp
      ring
    rw [e]
    exact div_le_div₀ (norm_nonneg _) hlo' (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le hhi 2)
  · have e : 4 * (1 + η) / s ^ 2 = (1 + η) / (s / 2) ^ 2 := by
      field_simp
      ring
    rw [e]
    exact div_le_div₀ ((norm_nonneg _).trans hhi') hhi' (pow_pos (half_pos hs0) 2)
      (pow_le_pow_left₀ (half_pos hs0).le hlo 2)

/-- The common part of the two versions of Lemma 2.3 (i): `γ` is the width of the annulus, `η`
bounds the error term and `d²` bounds from below the constant of Lemma 2.2. -/
private theorem norm_normKernelN_bounds {γ : ℝ} (hγ : 1 ≤ γ) {n : ℕ} (hn : 1 ≤ n) {w z : ℂ}
    (hw : w ∈ bulk γ n) (hz : z ∈ ball w ((1 - ‖w‖ ^ 2) / 2)) {η d : ℝ}
    (hη : (3 * γ + 1) * Real.exp (-γ) ≤ η) (hd : 0 < d)
    (hdc : d ^ 2 ≤ 1 - Real.exp (-(2 * γ)) * (1 + 2 * γ)) :
    0 < 1 - ‖w‖ ^ 2 ∧ 4 / 9 * (1 - η) / (1 - ‖w‖ ^ 2) ≤ ‖normKernelN n z w‖ ∧
      ‖normKernelN n z w‖ ≤ 4 * (1 + η) / d / (1 - ‖w‖ ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hwb : ‖w‖ < 1 - γ / n := hw
  have hw1 : ‖w‖ < 1 := by linarith [div_pos (zero_lt_one.trans_le hγ) hn0]
  have hγn : γ < n := by
    have h : γ / n < 1 := by linarith [norm_nonneg w]
    rwa [div_lt_one hn0] at h
  set s : ℝ := 1 - ‖w‖ ^ 2 with hs
  have hs0 : 0 < s := sub_pos.2 (pow_lt_one₀ (norm_nonneg _) hw1 two_ne_zero)
  have herr : ‖w‖ ^ (n + 1) * ((n + 1 : ℕ) * (3 * s / 2) + 1) ≤ η := by
    refine (kernelError_le hγ (N := n + 1) ?_ (norm_nonneg w) ?_).trans hη
    · push_cast
      linarith
    · refine hwb.le.trans (sub_le_sub_left ?_ 1)
      push_cast
      gcongr
      linarith
  obtain ⟨hlo, hhi⟩ := norm_bergmanKernelN_near hw1 hz herr
  rw [← hs] at hlo hhi
  obtain ⟨hK1, hK2, hK3⟩ := lemma2_2_i (zero_lt_one.trans_le hγ) hn hwb.le
  rw [← hs] at hK3
  have hsq1 : d / s ≤ √‖bergmanKernelN n w w‖ := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ hK1)
    rw [hK3, div_pow, mul_one_div]
    exact div_le_div_of_nonneg_right hdc (sq_nonneg _)
  have hsq2 : √‖bergmanKernelN n w w‖ ≤ 1 / s := by
    refine (Real.sqrt_le_left (by positivity)).2 (hK2.trans_eq ?_)
    rw [hK3, div_pow, one_pow]
  have hsq0 : 0 < √‖bergmanKernelN n w w‖ := (div_pos hd hs0).trans_le hsq1
  have hκ : ‖normKernelN n z w‖ = ‖bergmanKernelN n z w‖ / √‖bergmanKernelN n w w‖ := by
    rw [normKernelN, norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [hκ]
  refine ⟨hs0, ?_, ?_⟩
  · have e : 4 / 9 * (1 - η) / s = 4 / 9 * (1 - η) / s ^ 2 / (1 / s) := by field_simp
    rw [e]
    exact div_le_div₀ (norm_nonneg _) hlo hsq0 hsq2
  · have e : 4 * (1 + η) / d / s = 4 * (1 + η) / s ^ 2 / (d / s) := by field_simp
    rw [e]
    exact div_le_div₀ ((norm_nonneg _).trans hhi) hhi (div_pos hd hs0) hsq1

/-- **Lemma 2.3 (i)**, corrected: `γ₀ = 4`, with the printed lower constant `1/4`, and with `5` in
place of the printed `9/4`, which is not right for any `γ₀`: see
`lemma2_3_i_upper_printed_false`. -/
theorem lemma2_3_i {n : ℕ} (hn : 1 ≤ n) {w z : ℂ} (hw : w ∈ bulk 4 n)
    (hz : z ∈ ball w ((1 - ‖w‖ ^ 2) / 2)) :
    1 / (4 * (1 - ‖w‖ ^ 2)) ≤ ‖normKernelN n z w‖ ∧
      ‖normKernelN n z w‖ ≤ 5 / (1 - ‖w‖ ^ 2) := by
  have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h4 : (54.5 : ℝ) ≤ Real.exp 4 := by
    have h := pow_le_pow_left₀ (by norm_num) he 4
    rw [← Real.exp_natCast_mul] at h
    norm_num at h ⊢
    linarith
  have h8 : (2900 : ℝ) ≤ Real.exp 8 := by
    have h := pow_le_pow_left₀ (by norm_num) h4 2
    rw [← Real.exp_natCast_mul] at h
    norm_num at h ⊢
    linarith
  have hη : (3 * 4 + 1) * Real.exp (-4) ≤ 0.24 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hc : (0.992 : ℝ) ^ 2 ≤ 1 - Real.exp (-(2 * 4)) * (1 + 2 * 4) := by
    have h : Real.exp (-8) ≤ 1 / 2900 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h8
    norm_num
    linarith
  obtain ⟨hs, hlow, hup⟩ := norm_normKernelN_bounds (γ := 4) (by norm_num) hn hw hz hη
    (by norm_num : (0 : ℝ) < 0.992) hc
  constructor
  · refine le_trans ?_ hlow
    rw [div_le_div_iff₀ (by positivity) hs]
    linarith
  · refine hup.trans (div_le_div_of_nonneg_right ?_ hs.le)
    norm_num

/-- Lemma 2.3 (i) for `γ₀ = 3`, the value of the paper, with other constants. -/
theorem lemma2_3_i_three {n : ℕ} (hn : 1 ≤ n) {w z : ℂ} (hw : w ∈ bulk 3 n)
    (hz : z ∈ ball w ((1 - ‖w‖ ^ 2) / 2)) :
    1 / (5 * (1 - ‖w‖ ^ 2)) ≤ ‖normKernelN n z w‖ ∧
      ‖normKernelN n z w‖ ≤ 7 / (1 - ‖w‖ ^ 2) := by
  have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (20 : ℝ) ≤ Real.exp 3 := by
    have h := pow_le_pow_left₀ (by norm_num) he 3
    rw [← Real.exp_natCast_mul] at h
    norm_num at h ⊢
    linarith
  have h6 : (400 : ℝ) ≤ Real.exp 6 := by
    have h := pow_le_pow_left₀ (by norm_num) h3 2
    rw [← Real.exp_natCast_mul] at h
    norm_num at h ⊢
    linarith
  have hη : (3 * 3 + 1) * Real.exp (-3) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hc : (6 / 7 : ℝ) ^ 2 ≤ 1 - Real.exp (-(2 * 3)) * (1 + 2 * 3) := by
    have h : Real.exp (-6) ≤ 1 / 400 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h6
    norm_num
    linarith
  obtain ⟨hs, hlow, hup⟩ := norm_normKernelN_bounds (γ := 3) (by norm_num) hn hw hz hη
    (by norm_num : (0 : ℝ) < 6 / 7) hc
  constructor
  · refine le_trans ?_ hlow
    rw [div_le_div_iff₀ (by positivity) hs]
    linarith
  · refine hup.trans (div_le_div_of_nonneg_right ?_ hs.le)
    norm_num

/-- The upper bound of Lemma 2.3 (i) is false with the printed constant `9/4`, whatever `γ₀` is. -/
theorem lemma2_3_i_upper_printed_false :
    ¬ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ n : ℕ, 1 ≤ n → ∀ w ∈ bulk γ₀ n, ∀ z ∈ ball w ((1 - ‖w‖ ^ 2) / 2),
      ‖normKernelN n z w‖ ≤ 9 / (4 * (1 - ‖w‖ ^ 2)) := by
  rintro ⟨γ₀, -, h⟩
  set w : ℂ := ((9 / 10 : ℝ) : ℂ) with hwdef
  set z : ℂ := ((994 / 1000 : ℝ) : ℂ) with hzdef
  have hw : ‖w‖ = 9 / 10 := by rw [hwdef, Complex.norm_of_nonneg (by norm_num)]
  have hz : ‖z‖ = 994 / 1000 := by rw [hzdef, Complex.norm_of_nonneg (by norm_num)]
  have hzw : z ∈ ball w ((1 - ‖w‖ ^ 2) / 2) := by
    have e : z - w = ((94 / 1000 : ℝ) : ℂ) := by
      rw [hzdef, hwdef]; push_cast; norm_num
    rw [mem_ball_iff_norm, e, hw, Complex.norm_of_nonneg (by norm_num)]
    norm_num
  have hbulk : ∀ᶠ n : ℕ in atTop, w ∈ bulk γ₀ n := by
    filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat γ₀).eventually_lt_const
      (show (0 : ℝ) < 1 / 10 by norm_num)] with n hn
    change ‖w‖ < 1 - γ₀ / n
    rw [hw]
    linarith
  have hlim : Tendsto (fun n ↦ ‖normKernelN n z w‖) atTop
      (𝓝 ‖bergmanKernel z w / (√‖bergmanKernel w w‖ : ℝ)‖) := by
    have hw1 : ‖w‖ < 1 := by rw [hw]; norm_num
    have hz1 : ‖z‖ < 1 := by rw [hz]; norm_num
    refine ((tendsto_bergmanKernelN hz1 hw1).div ?_ ?_).norm
    · exact (Complex.continuous_ofReal.tendsto _).comp
        (tendsto_bergmanKernelN hw1 hw1).norm.sqrt
    · rw [Complex.ofReal_ne_zero, norm_bergmanKernel_self, hw]
      exact (Real.sqrt_pos.2 (by norm_num)).ne'
  have hle : ‖bergmanKernel z w / (√‖bergmanKernel w w‖ : ℝ)‖ ≤ 9 / (4 * (1 - ‖w‖ ^ 2)) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [hbulk, eventually_ge_atTop 1] with n hn hn1
    exact h n hn1 w hn z hzw
  have hsqrt : √‖bergmanKernel w w‖ = 100 / 19 := by
    rw [norm_bergmanKernel_self, hw, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have hk : bergmanKernel z w = (((1 / (1 - 994 / 1000 * (9 / 10)) ^ 2 : ℝ)) : ℂ) := by
    rw [bergmanKernel, hzdef, hwdef, Complex.conj_ofReal]
    push_cast
    ring
  rw [hsqrt, hk, hw, norm_div, Complex.norm_of_nonneg (by norm_num),
    Complex.norm_of_nonneg (by norm_num)] at hle
  norm_num at hle

/-- Lemma 2.3 (i) is false as it is printed. -/
theorem lemma2_3_i_printed_false :
    ¬ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ n : ℕ, 1 ≤ n → ∀ w ∈ bulk γ₀ n, ∀ z ∈ ball w ((1 - ‖w‖ ^ 2) / 2),
      1 / (4 * (1 - ‖w‖ ^ 2)) ≤ ‖normKernelN n z w‖ ∧
        ‖normKernelN n z w‖ ≤ 9 / (4 * (1 - ‖w‖ ^ 2)) := by
  rintro ⟨γ₀, hγ₀, h⟩
  exact lemma2_3_i_upper_printed_false
    ⟨γ₀, hγ₀, fun n hn w hw z hz ↦ (h n hn w hw z hz).2⟩

/-- The variation of `kₙ(·, w)` in a disc of radius `ε / n` around `w`. -/
private theorem norm_bergmanKernelN_sub_self_le {n : ℕ} (hn : 1 ≤ n) {w z : ℂ} (hw : ‖w‖ < 1)
    {ε : ℝ} (hε1 : ε ≤ 1) (hz : z ∈ ball w (ε / n)) :
    ‖bergmanKernelN n z w - bergmanKernelN n w w‖ ≤ 6 * ε * n ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [mem_ball_iff_norm] at hz
  have hε0 : 0 ≤ ε := by
    have h := (norm_nonneg _).trans_lt hz
    rw [div_pos_iff_of_pos_right hn0] at h
    exact h.le
  set M : ℝ := 1 + 1 / n with hM
  have hM1 : 1 ≤ M := by
    have : (0 : ℝ) ≤ 1 / n := by positivity
    linarith
  have hMn : M ^ n ≤ 3 := by
    have h := pow_le_pow_left₀ (zero_le_one.trans hM1)
      (show M ≤ Real.exp (1 / n) by rw [hM, add_comm]; exact Real.add_one_le_exp _) n
    rw [← Real.exp_natCast_mul, mul_one_div_cancel hn0.ne'] at h
    linarith [Real.exp_one_lt_d9]
  have hwM : ‖w‖ ≤ M := hw.le.trans hM1
  have hzM : ‖z‖ ≤ M := by
    have h := norm_le_norm_add_norm_sub' z w
    have : ε / n ≤ 1 / n := div_le_div_of_nonneg_right hε1 hn0.le
    linarith
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ‖((k : ℂ) + 1) * (z * conj w) ^ k - ((k : ℂ) + 1) * (w * conj w) ^ k‖ ≤
        ((k : ℝ) + 1) * k * (3 * (ε / n)) := by
    intro k hk
    rw [Finset.mem_range_succ_iff] at hk
    have hpow : ‖z ^ k - w ^ k‖ ≤ k * (3 * (ε / n)) := by
      have hsum : ‖∑ i ∈ Finset.range k, z ^ i * w ^ (k - 1 - i)‖ ≤ k * 3 := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ 3 fun i hi ↦ ?_).trans_eq (by simp)
        rw [Finset.mem_range] at hi
        rw [norm_mul, norm_pow, norm_pow]
        refine le_trans ?_ hMn
        refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzM _)
          (pow_le_pow_left₀ (norm_nonneg _) hwM _) (by positivity) (by positivity)).trans ?_
        rw [← pow_add]
        exact pow_le_pow_right₀ hM1 (by omega)
      rw [← geom_sum₂_mul z w k, norm_mul]
      refine (mul_le_mul hsum hz.le (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
    rw [← mul_sub, mul_pow, mul_pow, ← sub_mul, norm_mul, norm_mul, norm_natCast_add_one,
      norm_pow, Complex.norm_conj, mul_assoc ((k : ℝ) + 1)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hw.le)).trans hpow
  have hsum : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), ((k : ℝ) + 1) * k =
      m * (m + 1) * (m + 2) / 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [bergmanKernelN, bergmanKernelN, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ hterm).trans ?_
  rw [← Finset.sum_mul, hsum]
  have e : (n : ℝ) * (n + 1) * (n + 2) / 3 * (3 * (ε / n)) = ε * ((n + 1) * (n + 2)) := by
    field_simp
  rw [e]
  have h : ((n : ℝ) + 1) * (n + 2) ≤ 6 * n ^ 2 := by nlinarith
  exact (mul_le_mul_of_nonneg_left h hε0).trans_eq (by ring)

/-- The last step of Lemma 2.3 (ii): if `K` is comparable with `n²` and `x` is close to `K`, then
`x / √K` is comparable with `n`. -/
private lemma div_sqrt_bounds {E n K x δ : ℝ} (hE0 : 0 < E) (hE1 : E ≤ 1) (hn0 : 0 < n)
    (hKlo : (E * n / 2) ^ 2 ≤ K) (hKhi : K ≤ (2 * n) ^ 2) (hδ : 8 * δ ≤ E ^ 2 * n ^ 2)
    (hx : |x - K| ≤ δ) : n / max 3 (4 / E) ≤ x / √K ∧ x / √K ≤ max 3 (4 / E) * n := by
  have hq0 : 0 < E * n / 2 := by positivity
  set q : ℝ := √K with hq
  have hqlo : E * n / 2 ≤ q := Real.le_sqrt_of_sq_le hKlo
  have hqhi : q ≤ 2 * n := (Real.sqrt_le_left (by positivity)).2 hKhi
  have hqpos : 0 < q := hq0.trans_le hqlo
  have hqq : q ^ 2 = K := Real.sq_sqrt ((sq_nonneg _).trans hKlo)
  have herr : δ ≤ E * n / 4 * q := by
    have h2 := mul_le_mul_of_nonneg_left hqlo (show 0 ≤ E * n / 4 by positivity)
    nlinarith
  rw [abs_le] at hx
  constructor
  · have h1 : n / max 3 (4 / E) ≤ E * n / 4 := by
      refine (div_le_div_of_nonneg_left hn0.le (by positivity) (le_max_right _ _)).trans_eq ?_
      field_simp
    refine h1.trans ?_
    rw [le_div_iff₀ hqpos]
    have h2 := mul_le_mul_of_nonneg_right
      (show E * n / 4 ≤ q - E * n / 4 by linarith) hqpos.le
    nlinarith
  · have h1 : 3 * n ≤ max 3 (4 / E) * n :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hn0.le
    refine le_trans ?_ h1
    rw [div_le_iff₀ hqpos]
    have : E * n / 4 ≤ n / 4 := by
      have := mul_le_mul_of_nonneg_right hE1 hn0.le
      linarith
    have h3 := mul_le_mul_of_nonneg_right
      (show q + E * n / 4 ≤ 3 * n by linarith) hqpos.le
    nlinarith

/-- **Lemma 2.3 (ii)**: near the boundary the normalized kernel is comparable with `n` in discs of
radius `ε / n`. -/
theorem lemma2_3_ii {γ : ℝ} (hγ : 0 < γ) :
    ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧ ∀ n : ℕ, γ < n → ∀ w ∈ annulus γ n, ∀ z ∈ ball w (ε / n),
      n / K ≤ ‖normKernelN n z w‖ ∧ ‖normKernelN n z w‖ ≤ K * n := by
  set E : ℝ := Real.exp (-(2 * γ)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set ε : ℝ := min 1 (E ^ 2 / 48) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  refine ⟨max 3 (4 / E), ε, lt_max_of_lt_left three_pos, hε0, fun n hn w hw z hz ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := hγ.trans hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 0 < n by exact_mod_cast hn0)
  set K : ℝ := ‖bergmanKernelN n w w‖ with hK
  have hKeq : bergmanKernelN n w w = (K : ℂ) := by
    rw [hK, norm_bergmanKernelN_self, bergmanKernelN_self]
  have hdiff := norm_bergmanKernelN_sub_self_le (by exact_mod_cast hn1) hw.2
    (show ε ≤ 1 from min_le_left _ _) hz
  have hKlo : (E * n / 2) ^ 2 ≤ K := by
    refine le_trans (le_of_eq ?_) (lemma2_2_ii_lower hγ hn hw)
    have e : Real.exp (-(4 * γ)) = E ^ 2 := by
      rw [hE, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [e]; ring
  have hKhi : K ≤ (2 * n) ^ 2 := by
    refine (norm_bergmanKernelN_self_le n hw.2.le).trans ?_
    nlinarith
  have hκ : ‖normKernelN n z w‖ = ‖bergmanKernelN n z w‖ / √K := by
    rw [normKernelN, norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [hKeq] at hdiff
  rw [hκ]
  have hx : |‖bergmanKernelN n z w‖ - K| ≤ 6 * ε * n ^ 2 := by
    have h := (abs_norm_sub_norm_le (bergmanKernelN n z w) (K : ℂ)).trans hdiff
    rwa [Complex.norm_of_nonneg (norm_nonneg _ : 0 ≤ K)] at h
  refine div_sqrt_bounds hE0 hE1 hn0 hKlo hKhi ?_ hx
  have h1 : 48 * ε ≤ E ^ 2 := by
    linarith [min_le_right (1 : ℝ) (E ^ 2 / 48), hε]
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (n : ℝ))]

end MZPolynomials
