/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZPolynomials.Reflection
public import MZPolynomials.WeakLimits

/-!
# The example at the end of the paper

The family (43) and the last remarks of the paper, except the one on the weak limit in `ℂ`.
Statement (iii) of the example is not true for all the choices of `αₙ` allowed in the paper; it is
true if and only if `αₙ` stays away from `1` (see E-10 in `NOTEBOOK.md`).

The mean of `|p|²` over the `n` points `(1 - γ/n) e^{2πik/n}` is computed with Parseval's identity
for `ℤ / n`: it is at most `2 ‖p‖²`, and it controls the norm of the polynomials of degree less than
`n`. The leading term of a polynomial of degree `n`, which vanishes on these points, is controlled
by the value at the remaining point `αₙ e^{2πi/n²}`. Parts (i) and (ii) and the necessity of the
condition use the polynomials `zⁿ - c`.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-! ### Sums over the roots of unity -/

private lemma exp_root_eq_pow (n k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * k / n) =
      Complex.exp (2 * Real.pi * Complex.I / n) ^ k := by
  rw [← Complex.exp_natCast_mul]
  congr 1
  ring

/-- Orthogonality of the characters of `ℤ / n`. -/
private lemma sum_pow_mul_conj_pow {n i j : ℕ} (hi : i < n) (hj : j < n) :
    ∑ k ∈ Finset.range n, (Complex.exp (2 * Real.pi * Complex.I / n) ^ k) ^ i *
      conj ((Complex.exp (2 * Real.pi * Complex.I / n) ^ k) ^ j) =
      if i = j then (n : ℂ) else 0 := by
  have hn : n ≠ 0 := by omega
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hconj : conj ζ = ζ⁻¹ :=
    (Complex.inv_eq_conj (hprim.norm'_eq_one hn)).symm
  set x := ζ ^ i * (ζ⁻¹) ^ j with hx
  have hterm : ∀ k, (ζ ^ k) ^ i * conj ((ζ ^ k) ^ j) = x ^ k := by
    intro k
    simp only [map_pow, hconj, hx, mul_pow, ← pow_mul, mul_comm k]
  simp only [hterm]
  have hx1 : x = 1 ↔ i = j := by
    rw [hx, inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ hζ0)]
    exact ⟨fun h ↦ hprim.pow_inj hi hj h, fun h ↦ by rw [h]⟩
  split_ifs with h
  · simp [hx1.2 h]
  · have hxn : x ^ n = 1 := by
      rw [hx, mul_pow, ← pow_mul, ← pow_mul, mul_comm i, mul_comm j, pow_mul, pow_mul,
        inv_pow, hprim.pow_eq_one]
      simp
    rw [geom_sum_eq (mt hx1.1 h), hxn, sub_self, zero_div]

/-- Parseval's identity for `ℤ / n`. -/
private lemma sum_norm_sq_sum_roots (n : ℕ) (b : ℕ → ℂ) :
    ∑ k ∈ Finset.range n, ‖∑ i ∈ Finset.range n,
        b i * (Complex.exp (2 * Real.pi * Complex.I / n) ^ k) ^ i‖ ^ 2 =
      n * ∑ i ∈ Finset.range n, ‖b i‖ ^ 2 := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n) with hζ
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_comm]
  have h : ∀ j ∈ Finset.range n,
      ∑ k ∈ Finset.range n, b i * (ζ ^ k) ^ i * conj (b j * (ζ ^ k) ^ j) =
        if i = j then n * (b i * conj (b j)) else 0 := by
    intro j hj
    have := sum_pow_mul_conj_pow (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)
    rw [← hζ] at this
    calc _ = b i * conj (b j) * ∑ k ∈ Finset.range n, (ζ ^ k) ^ i * conj ((ζ ^ k) ^ j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul]; ring
      _ = _ := by rw [this]; split_ifs <;> ring
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq, ite_eq_left hi]

/-! ### The norm of `H²` for polynomials -/

/-- The square of the norm of a polynomial in `H²`. -/
private noncomputable def normSqH (p : ℂ[X]) : ℝ :=
  Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1

private lemma normSqH_eq_sum {p : ℂ[X]} {m : ℕ} (hp : p.natDegree < m) :
    normSqH p = ∑ k ∈ Finset.range m, ‖p.coeff k‖ ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt hp)
  exact circleAverage_norm_eval_sq_of_natDegree_le (Nat.lt_succ_iff.1 hp)

private lemma normSqH_nonneg (p : ℂ[X]) : 0 ≤ normSqH p :=
  Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ sq_nonneg _

private lemma one_le_normSqH_X_pow_sub_C {n : ℕ} (hn : 0 < n) (c : ℂ) :
    1 ≤ normSqH (X ^ n - C c) := by
  rw [normSqH_eq_sum (Nat.lt_succ_of_le (natDegree_X_pow_sub_C (R := ℂ) (n := n) c).le)]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by positivity)
    (Finset.self_mem_range_succ n))
  simp [coeff_C, hn.ne']

/-- The decomposition `p(z) = z q(z) + p(0)`, with `q = p.divX`. -/
private lemma eval_eq_mul_eval_divX_add (p : ℂ[X]) (z : ℂ) :
    p.eval z = z * p.divX.eval z + p.coeff 0 := by
  conv_lhs => rw [← X_mul_divX_add p]
  rw [eval_add, eval_mul, eval_X, eval_C]

/-- Pythagoras for the decomposition `p(z) = z q(z) + p(0)`. -/
private lemma normSqH_eq_add_divX {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    normSqH p = ‖p.coeff 0‖ ^ 2 + normSqH p.divX := by
  have hq : p.divX.natDegree ≤ n := by
    rw [natDegree_divX_eq_natDegree_tsub_one]; lia
  rw [normSqH_eq_sum (m := n + 1 + 1) (by lia), normSqH_eq_sum (Nat.lt_succ_of_le hq),
    Finset.sum_range_succ', add_comm]
  simp only [coeff_divX]

/-- The kernel of `𝒫ₙ` on the diagonal is at most the one of `H²`. -/
private lemma norm_hardyKernelN_self_le (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖hardyKernelN n z z‖ ≤ (1 - ‖z‖ ^ 2)⁻¹ := by
  have h1 : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
  rw [norm_hardyKernelN_self]
  simp only [pow_mul]
  rw [← tsum_geometric_of_lt_one (by positivity) h1]
  exact (summable_geometric_of_lt_one (by positivity) h1).sum_le_tsum _ fun _ _ ↦ by positivity

/-- The norm of a polynomial of degree less than `n`, by sampling at the `n`-th roots of unity. -/
theorem inv_mul_sum_norm_eval_sq_roots_of_unity {n : ℕ} {p : ℂ[X]} (hp : p.degree < n) :
    (1 / n : ℝ) * ∑ k : Fin n, ‖p.eval (Complex.exp (2 * Real.pi * Complex.I * k / n))‖ ^ 2 =
      Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : p = 0 := by
      ext m
      rw [degree_lt_iff_coeff_zero] at hp
      exact hp m (Nat.zero_le _)
    simp [this, Real.circleAverage_const]
  have hdeg : p.natDegree < n := by
    rcases eq_or_ne p 0 with rfl | h0
    · simpa using hn
    · exact (natDegree_lt_iff_degree_lt h0).2 hp
  have heval : ∀ k : ℕ, p.eval (Complex.exp (2 * Real.pi * Complex.I * k / n)) =
      ∑ i ∈ Finset.range n, p.coeff i * (Complex.exp (2 * Real.pi * Complex.I / n) ^ k) ^ i :=
    fun k ↦ by rw [exp_root_eq_pow, eval_eq_sum_range' hdeg]
  rw [Fin.sum_univ_eq_sum_range
    fun k : ℕ ↦ ‖p.eval (Complex.exp (2 * Real.pi * Complex.I * k / n))‖ ^ 2]
  simp only [heval, sum_norm_sq_sum_roots]
  rw [← normSqH, normSqH_eq_sum hdeg]
  field_simp

/-! ### The family (43) -/

/-- The points of (43) near the unit circle. -/
private noncomputable def circlePt (γ : ℝ) (n k : ℕ) : ℂ :=
  ((1 - γ / n : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * k / n)

/-- The remaining point of (43). -/
private noncomputable def extraPt (α : ℕ → ℝ) (n : ℕ) : ℂ :=
  (α n : ℂ) * Complex.exp (2 * Real.pi * Complex.I / n ^ 2)

private lemma exampleSet_eq (γ : ℝ) (α : ℕ → ℝ) (n : ℕ) :
    exampleSet γ α n = (range fun k : Fin n ↦ circlePt γ n k) ∪ {extraPt α n} := rfl

private lemma norm_exp_root (n k : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * k / n)‖ = 1 := by
  have h : (2 * Real.pi * Complex.I * k / n : ℂ) =
      ((2 * Real.pi * k / n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_two_pi_I_div_sq (n : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / n ^ 2)‖ = 1 := by
  have h := norm_exp_root (n ^ 2) 1
  rwa [Nat.cast_one, mul_one, Nat.cast_pow] at h

private lemma norm_extraPt (α : ℕ → ℝ) (n : ℕ) : ‖extraPt α n‖ = |α n| := by
  rw [extraPt, norm_mul, norm_exp_two_pi_I_div_sq, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_circlePt (γ : ℝ) (n k : ℕ) : ‖circlePt γ n k‖ = |1 - γ / n| := by
  rw [circlePt, norm_mul, norm_exp_root, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma circlePt_pow {γ : ℝ} {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    circlePt γ n k ^ n = ((1 - γ / n : ℝ) : ℂ) ^ n := by
  rw [circlePt, mul_pow, exp_root_eq_pow, ← pow_mul, mul_comm k, pow_mul,
    (Complex.isPrimitiveRoot_exp n hn).pow_eq_one, one_pow, mul_one]

private lemma eval_X_pow_sub_circlePt {γ : ℝ} {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    (X ^ n - C (((1 - γ / n : ℝ) : ℂ) ^ n)).eval (circlePt γ n k) = 0 := by
  rw [eval_sub, eval_pow, eval_X, eval_C, circlePt_pow hn, sub_self]

private lemma eventually_natCast_gt (x : ℝ) : ∀ᶠ n : ℕ in atTop, x < n :=
  tendsto_natCast_atTop_atTop.eventually_gt_atTop x

/-- The radius `1 - γ/n` of the points near the circle is in `[-1, 1]` if `2 γ < n`. -/
private lemma abs_one_sub_div_le_one {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 2 * γ < n) :
    |1 - γ / n| ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : γ / n < 1 := by rw [div_lt_one hn0]; linarith
  have h2 : 0 < γ / n := div_pos hγ hn0
  rw [abs_le]
  constructor <;> linarith

/-- The mean of `|p|²` over the points of (43) near the unit circle. -/
private noncomputable def circleMean (γ : ℝ) (n : ℕ) (p : ℂ[X]) : ℝ :=
  (1 / n : ℝ) * ∑ k : Fin n, ‖p.eval (circlePt γ n k)‖ ^ 2

/-- The upper bound `2 ‖p‖²` for the mean over the points near the unit circle. -/
private lemma circleMean_le {γ : ℝ} {n : ℕ} (hn : 0 < n) (hs : |1 - γ / n| ≤ 1) {p : ℂ[X]}
    (hp : p.natDegree ≤ n) : circleMean γ n p ≤ 2 * normSqH p := by
  set s : ℂ := ((1 - γ / n : ℝ) : ℂ) with hsdef
  have hs1 : ‖s‖ ≤ 1 := by rwa [hsdef, Complex.norm_real, Real.norm_eq_abs]
  set b : ℕ → ℂ := fun i ↦ p.coeff i * s ^ i + if i = 0 then p.coeff n * s ^ n else 0 with hb
  have heval : ∀ k, p.eval (circlePt γ n k) = ∑ i ∈ Finset.range n,
      b i * (Complex.exp (2 * Real.pi * Complex.I / n) ^ k) ^ i := by
    intro k
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_range_succ, circlePt_pow hn.ne']
    simp only [hb, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_range, hn, ite_true, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [circlePt, exp_root_eq_pow, mul_pow, ← hsdef]
    ring
  have hmean : circleMean γ n p = ∑ i ∈ Finset.range n, ‖b i‖ ^ 2 := by
    rw [circleMean, Fin.sum_univ_eq_sum_range fun k ↦ ‖p.eval (circlePt γ n k)‖ ^ 2]
    simp only [heval, sum_norm_sq_sum_roots]
    field_simp
  have hmul : ∀ i j : ℕ, ‖p.coeff i * s ^ j‖ ≤ ‖p.coeff i‖ := fun i j ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hs1)
  have hle : ∀ i ∈ Finset.range n,
      ‖b i‖ ^ 2 ≤ 2 * ‖p.coeff i‖ ^ 2 + if i = 0 then 2 * ‖p.coeff n‖ ^ 2 else 0 := by
    intro i _
    simp only [hb]
    split_ifs with h
    · have h1 := (norm_add_le _ _).trans (add_le_add (hmul i i) (hmul n n))
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, sq_nonneg (‖p.coeff i‖ - ‖p.coeff n‖)]
    · rw [add_zero, add_zero]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hmul i i) 2, sq_nonneg ‖p.coeff i‖]
  rw [hmean, normSqH_eq_sum (Nat.lt_succ_of_le hp), Finset.sum_range_succ, mul_add,
    Finset.mul_sum]
  refine (Finset.sum_le_sum hle).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hn)]

/-- For a polynomial of degree less than `n`, the mean over the points near the unit circle
controls the norm. -/
private lemma normSqH_le_circleMean {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 2 * γ < n) {r : ℂ[X]}
    (hr : r.degree < n) : normSqH r ≤ Real.exp (4 * γ) * circleMean γ n r := by
  set s : ℂ := ((1 - γ / n : ℝ) : ℂ) with hsdef
  set q := r.comp (C s * X) with hq
  have hqeval : ∀ z, q.eval z = r.eval (s * z) := fun z ↦ by simp [hq]
  have hqdeg : q.degree < n := by
    rw [degree_lt_iff_coeff_zero] at hr ⊢
    intro m hm
    rw [hq, comp_C_mul_X_coeff, hr m hm, zero_mul]
  have h1 : circleMean γ n r = normSqH q := by
    rw [normSqH, ← inv_mul_sum_norm_eval_sq_roots_of_unity hqdeg, circleMean]
    simp only [hqeval, circlePt, ← hsdef]
  have h2 := circleAverage_dilation_exp hγ hn (natDegree_le_of_degree_le hr.le)
  rw [← hsdef] at h2
  have h3 : normSqH q = Real.circleAverage (fun z ↦ ‖r.eval (s * z)‖ ^ 2) 0 1 := by
    simp only [normSqH, hqeval]
  rw [← h3, ← h1, Real.exp_neg, ← normSqH] at h2
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).1 h2

/-- The term of the sampling sum at the point `αₙ e^{2πi/n²}`. -/
private noncomputable def extraTerm (α : ℕ → ℝ) (n : ℕ) (p : ℂ[X]) : ℝ :=
  ‖p.eval (extraPt α n)‖ ^ 2 / ‖hardyKernelN n (extraPt α n) (extraPt α n)‖

private lemma sampleSum_extraPt (α : ℕ → ℝ) (n : ℕ) (p : ℂ[X]) :
    sampleSum (hardyKernelN n) {extraPt α n} (fun z ↦ p.eval z) =
      ENNReal.ofReal (extraTerm α n p) := by
  rw [← Finset.coe_singleton, sampleSum_coe_finset _ fun a _ ↦ hardyKernelN_self_ne_zero n a,
    Finset.sum_singleton, extraTerm]

/-- A bound for the kernel at the remaining point gives one for the value there. -/
private lemma sq_norm_eval_extraPt_le {α : ℕ → ℝ} {n : ℕ} {d : ℝ}
    (hd : ‖hardyKernelN n (extraPt α n) (extraPt α n)‖ ≤ d) (p : ℂ[X]) :
    ‖p.eval (extraPt α n)‖ ^ 2 ≤ d * extraTerm α n p := by
  have hK := norm_pos_iff.2 (hardyKernelN_self_ne_zero n (extraPt α n))
  rw [extraTerm, ← mul_div_assoc, le_div_iff₀ hK, mul_comm d]
  exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)

/-- The estimate `|p(w)|² ≤ kₙ(w, w) ‖p‖²` with bounds for the kernel and the norm. -/
private lemma sq_norm_eval_le_mul {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) {w : ℂ} {d M : ℝ}
    (hd : ‖hardyKernelN n w w‖ ≤ d) (hM : normSqH p ≤ M) : ‖p.eval w‖ ^ 2 ≤ d * M :=
  (norm_eval_sq_le_hardy hp w).trans <|
    mul_le_mul hd hM (normSqH_nonneg p) ((norm_nonneg _).trans hd)

/-- The polynomial `zⁿ - (1 - γ/n)ⁿ` vanishes at the points near the circle. -/
private lemma sampleSum_circlePt_X_pow_sub {γ : ℝ} {n : ℕ} (hn : n ≠ 0) :
    sampleSum (hardyKernelN n) (range fun k : Fin n ↦ circlePt γ n k)
      (fun z ↦ (X ^ n - C (((1 - γ / n : ℝ) : ℂ) ^ n)).eval z) = 0 := by
  refine tsum_eq_zero_iff.2 fun ⟨_, k, hk⟩ ↦ ?_
  simp only [← hk, eval_X_pow_sub_circlePt hn, eNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, ENNReal.zero_div]

/-- The part of the sampling sum near the unit circle is comparable with `circleMean`. -/
private lemma sampleSum_circlePt {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 2 * γ < n) (p : ℂ[X]) :
    ∃ t : ℝ, sampleSum (hardyKernelN n) (range fun k : Fin n ↦ circlePt γ n k)
        (fun z ↦ p.eval z) = ENNReal.ofReal t ∧
      γ / Real.exp (4 * γ) * circleMean γ n p ≤ t ∧
      t ≤ 2 * γ / (1 - Real.exp (-(2 * γ))) * circleMean γ n p := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hnN : n ≠ 0 := by rintro rfl; simp at hn0
  have hγn : γ / n < 1 / 2 := by rw [div_lt_iff₀ hn0]; linarith
  have hγn0 : 0 < γ / n := div_pos hγ hn0
  set s : ℝ := 1 - γ / n with hsdef
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith
  set K : ℝ := ∑ j ∈ Finset.range (n + 1), s ^ (2 * j)
  have hKn : ∀ k, ‖hardyKernelN n (circlePt γ n k) (circlePt γ n k)‖ = K := fun k ↦ by
    rw [norm_hardyKernelN_self, norm_circlePt, ← hsdef, abs_of_pos hs0]
  have hmem : circlePt γ n 0 ∈ wideAnnulus γ n := by
    refine ⟨?_, ?_⟩ <;> rw [norm_circlePt, ← hsdef, abs_of_pos hs0]
    exact hs1.le.trans ((one_le_inv₀ hs0).2 hs1.le)
  obtain ⟨hlo, hhi⟩ := lemma3_1 hγ hn hmem
  rw [hKn] at hlo hhi
  have hc : 0 < (1 - Real.exp (-(2 * γ))) / (2 * γ) :=
    div_pos (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))) (by linarith)
  have hKpos : 0 < K := (mul_pos hc hn0).trans_le hlo
  have hinj : Function.Injective fun k : Fin n ↦ circlePt γ n k := by
    intro i j h
    simp only [circlePt, exp_root_eq_pow] at h
    have h' := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs0.ne') h
    exact Fin.ext ((Complex.isPrimitiveRoot_exp n hnN).pow_inj i.isLt j.isLt h')
  refine ⟨n / K * circleMean γ n p, ?_, ?_, ?_⟩
  · have h : n / K * circleMean γ n p = ∑ k : Fin n, ‖p.eval (circlePt γ n k)‖ ^ 2 / K := by
      rw [circleMean, ← Finset.sum_div]
      field_simp
    have hcoe : (range fun k : Fin n ↦ circlePt γ n k) =
        (Finset.univ.image fun k : Fin n ↦ circlePt γ n k : Finset ℂ) := by simp
    rw [hcoe, sampleSum_coe_finset _ fun a _ ↦ hardyKernelN_self_ne_zero n a,
      Finset.sum_image hinj.injOn, h]
    simp only [hKn]
  · have : 0 ≤ circleMean γ n p := by unfold circleMean; positivity
    refine mul_le_mul_of_nonneg_right ?_ this
    rw [le_div_iff₀ hKpos]
    calc γ / Real.exp (4 * γ) * K ≤ γ / Real.exp (4 * γ) * (Real.exp (4 * γ) / γ * n) := by
          gcongr
      _ = n := by field_simp
  · have : 0 ≤ circleMean γ n p := by unfold circleMean; positivity
    refine mul_le_mul_of_nonneg_right ?_ this
    rw [div_le_iff₀ hKpos]
    calc (n : ℝ) = 2 * γ / (1 - Real.exp (-(2 * γ))) *
          ((1 - Real.exp (-(2 * γ))) / (2 * γ) * n) := by
          have : 1 - Real.exp (-(2 * γ)) ≠ 0 := by
            have := Real.exp_lt_one_iff.2 (show -(2 * γ) < 0 by linarith)
            linarith
          field_simp
      _ ≤ _ := by
          have : 0 ≤ 1 - Real.exp (-(2 * γ)) := by
            have := Real.exp_lt_one_iff.2 (show -(2 * γ) < 0 by linarith)
            linarith
          gcongr

/-- To prove that (43) is a Marcinkiewicz–Zygmund family it is enough to bound the norm by the mean
over the points near the circle and the term at the remaining point: the upper bound holds for all
`αₙ`. -/
private lemma isMZHardy_exampleSet {γ : ℝ} (hγ : 0 < γ) {α : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, ∀ p : ℂ[X], p.natDegree ≤ n →
      c * normSqH p ≤ circleMean γ n p + extraTerm α n p) :
    IsMZHardy (exampleSet γ α) := by
  set m := γ / Real.exp (4 * γ)
  set M := 2 * γ / (1 - Real.exp (-(2 * γ)))
  have hm0 : 0 < m := div_pos hγ (Real.exp_pos _)
  have hM0 : 0 < M := div_pos (by linarith)
    (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith)))
  have hμ : 0 < min m 1 := lt_min hm0 one_pos
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h.and (eventually_natCast_gt (2 * γ)))
  refine ⟨min m 1 * c / 2, 2 * M + 1, by positivity, by positivity, n₀, fun n hn ↦ ?_⟩
  obtain ⟨hlow, hnγ⟩ := hn₀ n hn
  refine ⟨?_, fun p hp ↦ ?_⟩
  · rw [exampleSet_eq]
    exact (finite_range _).union (finite_singleton _)
  have hn0 : (0 : ℝ) < n := by linarith
  have hnN : 0 < n := by exact_mod_cast hn0
  obtain ⟨t, ht, htlo, hthi⟩ := sampleSum_circlePt hγ hnγ p
  have hS0 : 0 ≤ circleMean γ n p := by unfold circleMean; positivity
  have hE0 : 0 ≤ extraTerm α n p := by unfold extraTerm; positivity
  have := normSqH_nonneg p
  have hE : extraTerm α n p ≤ normSqH p := by
    have hK := norm_pos_iff.2 (hardyKernelN_self_ne_zero n (extraPt α n))
    rw [extraTerm, div_le_iff₀ hK, mul_comm]
    exact norm_eval_sq_le_hardy hp _
  have hs : |1 - γ / n| ≤ 1 := abs_one_sub_div_le_one hγ hnγ
  have hSN := circleMean_le hnN hs hp
  have ht0 : 0 ≤ t := (mul_nonneg hm0.le hS0).trans htlo
  have hH : hardySq (fun z ↦ p.eval z) = ENNReal.ofReal (normSqH p) :=
    hardySq_eval_eq_circleAverage p
  rw [hH, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    exampleSet_eq]
  constructor
  · have h1 : ENNReal.ofReal t ≤ sampleSum (hardyKernelN n)
        ((range fun k : Fin n ↦ circlePt γ n k) ∪ {extraPt α n}) (fun z ↦ p.eval z) :=
      ht ▸ sampleSum_mono subset_union_left
    have h2 := sampleSum_extraPt α n p ▸ sampleSum_mono (K := hardyKernelN n)
      (f := fun z ↦ p.eval z) (subset_union_right (s := range fun k : Fin n ↦ circlePt γ n k)
        (t := {extraPt α n}))
    have h3 : min m 1 * c / 2 * normSqH p ≤ max t (extraTerm α n p) := by
      have h4 : min m 1 * circleMean γ n p ≤ t :=
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hS0).trans htlo
      have h5 : min m 1 * extraTerm α n p ≤ extraTerm α n p :=
        mul_le_of_le_one_left hE0 (min_le_right _ _)
      have h6 := mul_le_mul_of_nonneg_left (hlow p hp) hμ.le
      have h7 := le_max_left t (extraTerm α n p)
      have h8 := le_max_right t (extraTerm α n p)
      linarith
    refine (ENNReal.ofReal_le_ofReal h3).trans ?_
    rw [ENNReal.ofReal_max]
    exact max_le h1 h2
  · refine sampleSum_union_le.trans ?_
    rw [ht, sampleSum_extraPt, ← ENNReal.ofReal_add ht0 hE0]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hthi.trans (mul_le_mul_of_nonneg_left hSN hM0.le)
    linarith

private lemma coeff_sub_leading (p : ℂ[X]) (c t : ℂ) (n m : ℕ) :
    (p - C c * (X ^ n - C t)).coeff m =
      p.coeff m - c * ((if m = n then 1 else 0) - if m = 0 then t else 0) := by
  rw [coeff_sub, coeff_C_mul, coeff_sub, coeff_X_pow, coeff_C]

/-- Subtracting the leading term in the form `c (zⁿ - t)` lowers the degree below `n`. -/
private lemma degree_sub_leading_lt {p : ℂ[X]} {n : ℕ} (hn : n ≠ 0) (hp : p.natDegree ≤ n)
    (t : ℂ) : (p - C (p.coeff n) * (X ^ n - C t)).degree < (n : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  have hm0 : m ≠ 0 := by omega
  rw [coeff_sub_leading, ite_eq_right hm0, sub_zero]
  rcases hm.eq_or_lt with rfl | h
  · rw [ite_eq_left rfl, mul_one, sub_self]
  · rw [ite_eq_right h.ne', mul_zero, sub_zero]
    exact coeff_eq_zero_of_natDegree_lt (hp.trans_lt h)

/-- The norm of `p = r + c (zⁿ - t)`, `|t| ≤ 1`. -/
private lemma normSqH_le_of_leading {p : ℂ[X]} {n : ℕ} (hn : n ≠ 0) (hp : p.natDegree ≤ n)
    {t : ℂ} (ht : ‖t‖ ≤ 1) :
    normSqH p ≤ 2 * normSqH (p - C (p.coeff n) * (X ^ n - C t)) + 3 * ‖p.coeff n‖ ^ 2 := by
  have hr := natDegree_le_of_degree_le (degree_sub_leading_lt hn hp t).le
  set c := p.coeff n with hc
  set r := p - C c * (X ^ n - C t) with hrdef
  have hcoeff : ∀ m, r.coeff m = p.coeff m - c * ((if m = n then 1 else 0) -
      if m = 0 then t else 0) := coeff_sub_leading p c t n
  have h1 : ∀ m ∈ Finset.range (n + 1), ‖p.coeff m‖ ^ 2 ≤ 2 * ‖r.coeff m‖ ^ 2 +
      ((if m = n then ‖c‖ ^ 2 else 0) + if m = 0 then 2 * ‖c‖ ^ 2 else 0) := by
    intro m _
    by_cases hmn : m = n
    · subst hmn
      rw [ite_eq_left rfl, ite_eq_right hn, ← hc, add_zero]
      nlinarith [sq_nonneg ‖r.coeff m‖]
    by_cases hm0 : m = 0
    · subst hm0
      rw [ite_eq_right hmn, ite_eq_left rfl, zero_add]
      have h2 : p.coeff 0 = r.coeff 0 - c * t := by
        rw [hcoeff, ite_eq_right hmn, ite_eq_left rfl]; ring
      have h6 : ‖p.coeff 0‖ ≤ ‖r.coeff 0‖ + ‖c‖ := by
        rw [h2]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
        gcongr
        exact mul_le_of_le_one_right (norm_nonneg _) ht
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h6 2, sq_nonneg (‖r.coeff 0‖ - ‖c‖)]
    · have h2 : r.coeff m = p.coeff m := by
        rw [hcoeff, ite_eq_right hmn, ite_eq_right hm0, sub_zero, mul_zero, sub_zero]
      rw [ite_eq_right hmn, ite_eq_right hm0, h2]
      nlinarith [sq_nonneg ‖p.coeff m‖]
  rw [normSqH_eq_sum (Nat.lt_succ_of_le hp), normSqH_eq_sum (Nat.lt_succ_of_le hr),
    Finset.mul_sum]
  refine (Finset.sum_le_sum h1).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left (Finset.self_mem_range_succ n), ite_eq_left (by simp)]
  ring

/-- The leading coefficient of `p` is controlled by the values at `β` of `p` and of
`r = p - c (zⁿ - (1 - γ/n)ⁿ)`, if `βⁿ` is small. -/
private lemma norm_leading_le {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 2 * γ < n) {c u v β : ℂ}
    (hβ : ‖β‖ ^ n ≤ Real.exp (-(2 * γ)) / 2)
    (h : u = v + c * (β ^ n - ((1 - γ / n : ℝ) : ℂ) ^ n)) :
    ‖c‖ ≤ 2 * Real.exp (2 * γ) * (‖u‖ + ‖v‖) := by
  have hn0 : (0 : ℝ) < n := by linarith
  set s : ℂ := ((1 - γ / n : ℝ) : ℂ) with hs
  have h1 : Real.exp (-(2 * γ)) / 2 ≤ ‖β ^ n - s ^ n‖ := by
    have h2 := exp_neg_two_mul_le_pow hγ.le hn.le
    have h3 : ‖β ^ n‖ ≤ Real.exp (-(2 * γ)) / 2 := by rwa [norm_pow]
    have h4 : ‖s ^ n‖ = (1 - γ / n) ^ n := by
      rw [norm_pow, hs, Complex.norm_real, Real.norm_of_nonneg]
      rw [sub_nonneg, div_le_one hn0]; linarith
    have h5 := norm_sub_norm_le (s ^ n) (β ^ n)
    rw [norm_sub_rev] at h5
    linarith
  have hcb : ‖c‖ * (Real.exp (-(2 * γ)) / 2) ≤ ‖u‖ + ‖v‖ := by
    refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg c)).trans ?_
    rw [← norm_mul]
    refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
    rw [h, add_sub_cancel_left]
  have h2 := mul_le_mul_of_nonneg_left hcb (by positivity : (0 : ℝ) ≤ 2 * Real.exp (2 * γ))
  refine le_trans (le_of_eq ?_) h2
  rw [Real.exp_neg]
  field_simp

/-- The sufficiency part of the exact condition. -/
private lemma isMZHardy_exampleSet_of_le {γ : ℝ} (hγ : 0 < γ) {α : ℕ → ℝ} (hα : ∀ n, 0 < α n)
    {a : ℝ} (ha1 : a < 1) (ha : ∀ᶠ n in atTop, α n ≤ a) : IsMZHardy (exampleSet γ α) := by
  obtain ⟨n₁, hn₁⟩ := ha.exists
  have ha0 : 0 ≤ a := (hα n₁).le.trans hn₁
  have ha2 : 0 < 1 - a ^ 2 := by nlinarith
  set d : ℝ := (1 - a ^ 2)⁻¹
  have hd1 : 1 ≤ d := (one_le_inv₀ ha2).2 (by nlinarith)
  set E : ℝ := Real.exp (4 * γ) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by linarith)
  refine isMZHardy_exampleSet hγ (c := (26 * E ^ 2 * d)⁻¹) (by positivity) ?_
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).eventually_le_const
    (show 0 < Real.exp (-(2 * γ)) / 2 by positivity)
  filter_upwards [hpow, ha, eventually_natCast_gt (2 * γ)] with n han hαa hn p hp
  rw [inv_mul_le_iff₀ (by positivity)]
  have hn0 : (0 : ℝ) < n := by linarith
  have hnN : n ≠ 0 := by rintro rfl; simp at hn0
  set s : ℂ := ((1 - γ / n : ℝ) : ℂ) with hs
  set c := p.coeff n
  set r : ℂ[X] := p - C c * (X ^ n - C (s ^ n)) with hr
  set β := extraPt α n with hβ
  have hrdeg : r.degree < n := degree_sub_leading_lt hnN hp _
  have hreval : ∀ z, p.eval z = r.eval z + c * (z ^ n - s ^ n) := fun z ↦ by
    simp [hr]
  have hrS : circleMean γ n r = circleMean γ n p := by
    unfold circleMean
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hreval (circlePt γ n k), circlePt_pow hnN, ← hs, sub_self, mul_zero, add_zero]
  have hS0 : 0 ≤ circleMean γ n p := by unfold circleMean; positivity
  have hP0 : 0 ≤ extraTerm α n p := by unfold extraTerm; positivity
  have hrN : normSqH r ≤ E * circleMean γ n p := hrS ▸ normSqH_le_circleMean hγ hn hrdeg
  have hβn : ‖β‖ = α n := by rw [hβ, norm_extraPt, abs_of_pos (hα n)]
  have hKβ : ‖hardyKernelN n β β‖ ≤ d := by
    refine (norm_hardyKernelN_self_le n (by rw [hβn]; linarith)).trans ?_
    rw [hβn]
    exact inv_anti₀ ha2 (by have := (hα n).le; gcongr)
  have hrβ : ‖r.eval β‖ ^ 2 ≤ d * (E * circleMean γ n p) :=
    sq_norm_eval_le_mul (natDegree_le_of_degree_le hrdeg.le) hKβ hrN
  have hpβ : ‖p.eval β‖ ^ 2 ≤ d * extraTerm α n p := sq_norm_eval_extraPt_le hKβ p
  have hc2 : ‖c‖ ^ 2 ≤ 8 * E * (d * extraTerm α n p + d * (E * circleMean γ n p)) := by
    have h1 : ‖c‖ ≤ 2 * Real.exp (2 * γ) * (‖p.eval β‖ + ‖r.eval β‖) :=
      norm_leading_le hγ hn (by rw [hβn]; exact (pow_le_pow_left₀ (hα n).le hαa n).trans han)
        (hreval β)
    have h3 : Real.exp (2 * γ) ^ 2 = E := by
      rw [hE, ← Real.exp_natCast_mul]
      ring_nf
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h5 : (‖p.eval β‖ + ‖r.eval β‖) ^ 2 ≤
        2 * (d * extraTerm α n p + d * (E * circleMean γ n p)) := by
      nlinarith [sq_nonneg (‖p.eval β‖ - ‖r.eval β‖)]
    rw [mul_pow, mul_pow, h3] at h4
    nlinarith [mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 4 * E)]
  have hN : normSqH p ≤ 2 * normSqH r + 3 * ‖c‖ ^ 2 := by
    refine normSqH_le_of_leading hnN hp ?_
    rw [norm_pow, hs, Complex.norm_real]
    exact pow_le_one₀ (norm_nonneg _) (abs_one_sub_div_le_one hγ hn)
  have hEd : E ≤ E ^ 2 * d := by
    calc E = E * 1 * 1 := by ring
      _ ≤ E * E * d := by gcongr
      _ = E ^ 2 * d := by ring
  have h1 := mul_le_mul_of_nonneg_right hEd hS0
  have h2 : E * d * extraTerm α n p ≤ E ^ 2 * d * extraTerm α n p := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hP0
    exact le_self_pow₀ hE1 two_ne_zero
  have h3 : 0 ≤ E ^ 2 * d * extraTerm α n p := by positivity
  nlinarith

/-- The point `αₙ e^{2πi/n²}` is a small perturbation of the point `0`. -/
private lemma perturbation_zero {α : ℕ → ℝ} {n : ℕ} (hhalf : |α n| ≤ 1 / 2) {p : ℂ[X]}
    (hp : p.natDegree ≤ n) (hn : p.divX.natDegree ≤ n) :
    ‖p.coeff 0‖ ^ 2 ≤ 2 * ‖p.eval (extraPt α n)‖ ^ 2 + 4 * α n ^ 2 * normSqH p ∧
      ‖p.eval (extraPt α n)‖ ^ 2 ≤ 2 * extraTerm α n p := by
  set a₀ := p.coeff 0
  set q := p.divX
  have hN : normSqH q ≤ normSqH p := by
    rw [normSqH_eq_add_divX hp]
    exact le_add_of_nonneg_left (sq_nonneg _)
  set β := extraPt α n
  have hβn : ‖β‖ = |α n| := norm_extraPt α n
  have hKβ : ‖hardyKernelN n β β‖ ≤ 2 := by
    refine (norm_hardyKernelN_self_le n (by rw [hβn]; linarith)).trans ?_
    have : ‖β‖ ^ 2 ≤ 1 / 4 := by
      rw [hβn]; nlinarith [abs_nonneg (α n)]
    exact inv_le_of_inv_le₀ two_pos (by linarith)
  have h6 : ‖q.eval β‖ ^ 2 ≤ 2 * normSqH p := sq_norm_eval_le_mul hn hKβ hN
  refine ⟨?_, ?_⟩
  · have h8 : ‖a₀‖ ≤ ‖p.eval β‖ + |α n| * ‖q.eval β‖ := by
      rw [← hβn, ← norm_mul]
      refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
      rw [eval_eq_mul_eval_divX_add p, add_sub_cancel_left]
    have h9 := mul_le_mul_of_nonneg_left h6 (sq_nonneg (α n))
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h8 2,
      sq_nonneg (‖p.eval β‖ - |α n| * ‖q.eval β‖), sq_abs (α n)]
  · exact sq_norm_eval_extraPt_le hKβ p

/-! ### The statements of the example -/

/-- **Example (i)**: if `0 < αₙ < 1 - γ/n`, the points of the family in the annulus `C_{γ/n}` are
not a Marcinkiewicz–Zygmund family. -/
theorem example_i {γ : ℝ} {α : ℕ → ℝ} (hα : ∀ n, 0 < α n)
    (hα1 : ∀ᶠ n : ℕ in atTop, α n < 1 - γ / n) :
    ¬ IsMZHardy fun n ↦ exampleSet γ α n ∩ annulus γ n := by
  rintro ⟨A, B, hA, -, n₀, h⟩
  obtain ⟨n, hn1, hn0, hnpos⟩ :=
    (hα1.and ((eventually_ge_atTop n₀).and (eventually_gt_atTop 0))).exists
  set p : ℂ[X] := X ^ n - C (((1 - γ / n : ℝ) : ℂ) ^ n) with hp
  have hsum : sampleSum (hardyKernelN n) (exampleSet γ α n ∩ annulus γ n)
      (fun z ↦ p.eval z) = 0 := by
    have hsub : exampleSet γ α n ∩ annulus γ n ⊆ range fun k : Fin n ↦ circlePt γ n k := by
      rintro a ⟨ha, haC⟩
      rw [exampleSet_eq] at ha
      rcases ha with ha | rfl
      · exact ha
      · have := haC.1
        rw [norm_extraPt, abs_of_pos (hα n)] at this
        linarith
    exact nonpos_iff_eq_zero.1
      ((sampleSum_mono hsub).trans_eq (sampleSum_circlePt_X_pow_sub hnpos.ne'))
  have hlow := ((h n hn0).2 p (natDegree_X_pow_sub_C _).le).1
  rw [hsum, hardySq_eval_eq_circleAverage, ← normSqH, ← ENNReal.ofReal_mul hA.le,
    nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hlow
  have := mul_le_mul_of_nonneg_left (one_le_normSqH_X_pow_sub_C hnpos
    (((1 - γ / n : ℝ) : ℂ) ^ n)) hA.le
  rw [← hp] at this
  linarith

/-- **Example (ii)**: the projected family is not a Marcinkiewicz–Zygmund family in `L²(𝕋)`. -/
theorem example_ii {γ : ℝ} {α : ℕ → ℝ} (hα : ∀ n, 0 < α n) :
    ¬ IsMZTorus fun n ↦ circleProj '' exampleSet γ α n := by
  rintro ⟨-, A, B, hA, -, n₀, h⟩
  have hlim : Tendsto (fun n : ℕ ↦ (2 * Real.pi / n) ^ 2 / n) atTop (𝓝 0) := by
    have h1 := tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)
    simpa using (h1.pow 2).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨n, hsmall, hn0, hnpos, hnγ⟩ := ((hlim.eventually_lt_const hA).and
    ((eventually_ge_atTop n₀).and ((eventually_gt_atTop 0).and (eventually_natCast_gt γ)))).exists
  set p : ℂ[X] := X ^ n - C 1 with hp
  set e : ℂ := Complex.exp (2 * Real.pi * Complex.I / n ^ 2) with he
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hs : 0 < 1 - γ / n := by rw [sub_pos, div_lt_one hnR]; exact hnγ
  have hproj : ∀ a ∈ circleProj '' exampleSet γ α n, a ≠ e → p.eval a = 0 := by
    rintro _ ⟨z, hz, rfl⟩ hne
    rw [exampleSet_eq] at hz
    rcases hz with ⟨k, rfl⟩ | rfl
    · have : circleProj (circlePt γ n k) =
          Complex.exp (2 * Real.pi * Complex.I / n) ^ (k : ℕ) := by
        rw [circlePt, circleProj_ofReal_mul hs, circleProj_of_norm_eq_one (norm_exp_root n k),
          exp_root_eq_pow]
      rw [this, hp, eval_sub, eval_pow, eval_X, eval_C, ← pow_mul, mul_comm (k : ℕ), pow_mul,
        (Complex.isPrimitiveRoot_exp n hnpos.ne').pow_eq_one, one_pow, sub_self]
    · refine absurd ?_ hne
      rw [extraPt, circleProj_ofReal_mul (hα n),
        circleProj_of_norm_eq_one (norm_exp_two_pi_I_div_sq n)]
  have hval : ‖p.eval e‖ ≤ 2 * Real.pi / n := by
    have h1 : e ^ n = Complex.exp (Complex.I * ((2 * Real.pi / n : ℝ) : ℂ)) := by
      rw [he, ← Complex.exp_natCast_mul]
      congr 1
      have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hnpos.ne'
      push_cast
      field_simp
    rw [hp, eval_sub, eval_pow, eval_X, eval_C, h1]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
    rw [Real.norm_of_nonneg (by positivity)]
  have hsum : ∑' a : circleProj '' exampleSet γ α n, ‖p.eval (a : ℂ)‖ₑ ^ 2 / n ≤
      ENNReal.ofReal ((2 * Real.pi / n) ^ 2 / n) := by
    set F : ℂ → ℝ≥0∞ := fun a ↦ ‖p.eval a‖ₑ ^ 2 / n with hF
    have hle : ∀ a : circleProj '' exampleSet γ α n,
        F a ≤ if (a : ℂ) = e then F e else 0 := by
      rintro ⟨z, hz⟩
      change F z ≤ if z = e then F e else 0
      split_ifs with h1
      · rw [h1]
      · simp [hF, hproj z hz h1]
    refine (tsum_le_tsum hle).trans ?_
    refine (tsum_comp_le_tsum_of_injective Subtype.val_injective
      fun a ↦ if a = e then F e else 0).trans ?_
    rw [tsum_ite_eq]
    simp only [hF]
    rw [ENNReal.ofReal_div_of_pos hnR, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast, ← ofReal_norm]
    gcongr
  have hlow := (((h n hn0).2 p (natDegree_X_pow_sub_C _).le).1).trans hsum
  rw [← normSqH, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlow
  have := mul_le_mul_of_nonneg_left (one_le_normSqH_X_pow_sub_C hnpos 1) hA.le
  rw [← hp] at this
  linarith

/-- **Example (iii)**, corrected: the family is a Marcinkiewicz–Zygmund family for `𝒫ₙ` in `H²(𝔻)`
if `αₙ → 0`; in the proof of the paper `αₙ = 1/n²`, and `αₙ = 0` for the modified set `Λ'ₙ`. -/
theorem example_iii {γ : ℝ} (hγ : 0 < γ) {α : ℕ → ℝ} (hα0 : Tendsto α atTop (𝓝 0)) :
    IsMZHardy (exampleSet γ α) := by
  set C₀ : ℝ := 8 * Real.exp (4 * γ) + 1 with hC₀
  have hC0 : 1 ≤ C₀ := by have := Real.exp_pos (4 * γ); linarith
  refine isMZHardy_exampleSet hγ (c := (8 * C₀)⁻¹) (by positivity) ?_
  have hα2 : Tendsto (fun n ↦ 4 * C₀ * α n ^ 2) atTop (𝓝 0) := by
    simpa using (hα0.pow 2).const_mul (4 * C₀)
  have habs : Tendsto (fun n ↦ |α n|) atTop (𝓝 0) := by simpa using hα0.abs
  filter_upwards [hα2.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    habs.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_natCast_gt (2 * γ)] with n hC hhalf hn p hp
  rw [inv_mul_le_iff₀ (by positivity)]
  have hn0 : (0 : ℝ) < n := by linarith
  have hnN : 0 < n := by exact_mod_cast hn0
  set a₀ := p.coeff 0
  set q := p.divX with hq
  have hpq : ∀ z, p.eval z = z * q.eval z + a₀ := eval_eq_mul_eval_divX_add p
  have hqdeg : q.natDegree < n := by
    rw [hq, natDegree_divX_eq_natDegree_tsub_one]; lia
  have hN : normSqH p = ‖a₀‖ ^ 2 + normSqH q := normSqH_eq_add_divX hp
  have hγn : γ / n < 1 / 2 := by rw [div_lt_iff₀ hn0]; linarith
  -- the norm of `q` in terms of the values of `p` at the points near the circle
  have hmean : circleMean γ n q ≤ 8 * (circleMean γ n p + ‖a₀‖ ^ 2) := by
    have h1 : ∀ k : Fin n, ‖q.eval (circlePt γ n k)‖ ^ 2 ≤
        8 * (‖p.eval (circlePt γ n k)‖ ^ 2 + ‖a₀‖ ^ 2) := by
      intro k
      have h2 : 1 / 2 ≤ ‖circlePt γ n k‖ := by
        rw [norm_circlePt]; exact le_trans (by linarith) (le_abs_self _)
      have h3 : ‖q.eval (circlePt γ n k)‖ / 2 ≤ ‖p.eval (circlePt γ n k)‖ + ‖a₀‖ := by
        refine le_trans ?_ (norm_sub_le _ _)
        rw [hpq, add_sub_cancel_right, norm_mul]
        nlinarith [norm_nonneg (q.eval (circlePt γ n k))]
      nlinarith [pow_le_pow_left₀ (by positivity) h3 2,
        sq_nonneg (‖p.eval (circlePt γ n k)‖ - ‖a₀‖)]
    have h4 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ h1 k
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h4
    refine (mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 1 / n)).trans_eq ?_
    rw [circleMean]
    field_simp
  have hq' : normSqH q ≤ Real.exp (4 * γ) * circleMean γ n q :=
    normSqH_le_circleMean hγ hn (degree_le_natDegree.trans_lt (by exact_mod_cast hqdeg))
  have hS0 : 0 ≤ circleMean γ n p := by unfold circleMean; positivity
  have h5 : normSqH p ≤ C₀ * (circleMean γ n p + ‖a₀‖ ^ 2) := by
    have := hq'.trans (mul_le_mul_of_nonneg_left hmean (Real.exp_pos _).le)
    rw [hN, hC₀] at *
    nlinarith
  obtain ⟨h7, h10⟩ := perturbation_zero hhalf hp hqdeg.le
  have hN0 := normSqH_nonneg p
  have h11 := mul_le_mul_of_nonneg_left h7 (zero_le_one.trans hC0)
  have h12 := mul_le_mul_of_nonneg_right hC hN0
  have h13 := mul_le_mul_of_nonneg_left h10 (zero_le_one.trans hC0)
  have h14 := mul_nonneg (zero_le_one.trans hC0) hS0
  have h15 : 0 ≤ extraTerm α n p := by unfold extraTerm; positivity
  have := mul_nonneg (zero_le_one.trans hC0) h15
  linarith

/-- If `αₙ` is close to `1`, the term of the sampling sum at the remaining point is small for the
polynomial `zⁿ - (1 - γ/n)ⁿ`. -/
private lemma extraTerm_X_pow_sub_le {γ : ℝ} (hγ : 0 < γ) {α : ℕ → ℝ} {n m : ℕ} {a : ℝ}
    (hm : 0 < m) (hmn : m ≤ n) (hn : 2 * γ < n) (ha0 : 0 < a) (ham : 1 / 2 ≤ a ^ (2 * m))
    (haα : a < α n) (hα1 : α n < 1) :
    extraTerm α n (X ^ n - C (((1 - γ / n : ℝ) : ℂ) ^ n)) ≤ 8 / m := by
  have : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hα0 : 0 < α n := ha0.trans haα
  have hβn : ‖extraPt α n‖ = α n := by rw [norm_extraPt, abs_of_pos hα0]
  have hK : (m : ℝ) / 2 ≤ ‖hardyKernelN n (extraPt α n) (extraPt α n)‖ := by
    rw [norm_hardyKernelN_self, hβn]
    calc (m : ℝ) / 2 = ∑ _k ∈ Finset.range m, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ k ∈ Finset.range m, α n ^ (2 * k) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk' : 2 * k ≤ 2 * m := by have := Finset.mem_range.1 hk; lia
          exact ham.trans ((pow_le_pow_of_le_one ha0.le (haα.trans hα1).le hk').trans
            (pow_le_pow_left₀ ha0.le haα.le _))
      _ ≤ ∑ k ∈ Finset.range (n + 1), α n ^ (2 * k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by lia))
            fun k _ _ ↦ pow_nonneg hα0.le _
  have hval : ‖(X ^ n - C (((1 - γ / n : ℝ) : ℂ) ^ n)).eval (extraPt α n)‖ ≤ 2 := by
    rw [eval_sub, eval_pow, eval_X, eval_C]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖extraPt α n‖ ^ n ≤ 1 := by
      rw [hβn]; exact pow_le_one₀ hα0.le hα1.le
    have h2 : ‖((1 - γ / n : ℝ) : ℂ)‖ ^ n ≤ 1 := by
      rw [Complex.norm_real]
      exact pow_le_one₀ (norm_nonneg _) (abs_one_sub_div_le_one hγ hn)
    rw [norm_pow, norm_pow]
    linarith
  rw [extraTerm]
  calc _ ≤ (2 : ℝ) ^ 2 / (m / 2) := by gcongr
    _ = 8 / m := by ring

/-- The exact condition: the family is a Marcinkiewicz–Zygmund family for `𝒫ₙ` in `H²(𝔻)` if and
only if the numbers `αₙ` stay away from `1`. -/
theorem example_iii_iff {γ : ℝ} (hγ : 0 < γ) {α : ℕ → ℝ} (hα : ∀ n, 0 < α n) (hα1 : ∀ n, α n < 1) :
    IsMZHardy (exampleSet γ α) ↔ ∃ a < 1, ∀ᶠ n in atTop, α n ≤ a := by
  refine ⟨?_, fun ⟨a, ha1, ha⟩ ↦ isMZHardy_exampleSet_of_le hγ hα ha1 ha⟩
  rintro ⟨A, B, hA, -, n₀, h⟩
  by_contra! hcon
  obtain ⟨m, hm⟩ := exists_nat_gt (8 / A)
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hmN : 0 < m := by exact_mod_cast hm0
  obtain ⟨a, ha, ham, ha0⟩ : ∃ a : ℝ, a < 1 ∧ 1 / 2 ≤ a ^ (2 * m) ∧ 0 < a := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (2 * m)) (𝓝[<] 1) (𝓝 1) := by
      have := (tendsto_id (x := 𝓝 (1 : ℝ))).pow (2 * m)
      rw [one_pow] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < x :=
      mem_nhdsWithin_of_mem_nhds (eventually_gt_nhds one_pos)
    have h3 : ∀ᶠ x : ℝ in 𝓝[<] 1, x < 1 := self_mem_nhdsWithin
    exact (h3.and ((h1.eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1)).and h2)).exists
  obtain ⟨n, hna, hn⟩ := ((hcon a ha).and_eventually
    ((eventually_ge_atTop n₀).and ((eventually_ge_atTop m).and
      (eventually_natCast_gt (2 * γ))))).exists
  obtain ⟨hn0, hnm, hnγ⟩ := hn
  have hnN : n ≠ 0 := by omega
  set s : ℂ := ((1 - γ / n : ℝ) : ℂ)
  set p : ℂ[X] := X ^ n - C (s ^ n) with hp
  have hlow := ((h n hn0).2 p (natDegree_X_pow_sub_C _).le).1
  have hsum : sampleSum (hardyKernelN n) (exampleSet γ α n) (fun z ↦ p.eval z) ≤
      ENNReal.ofReal (extraTerm α n p) := by
    rw [exampleSet_eq]
    refine sampleSum_union_le.trans_eq ?_
    rw [sampleSum_circlePt_X_pow_sub hnN, sampleSum_extraPt, zero_add]
  have hterm : extraTerm α n p ≤ 8 / m :=
    extraTerm_X_pow_sub_le hγ hmN hnm hnγ ha0 ham hna (hα1 n)
  have hfin := hlow.trans (hsum.trans (ENNReal.ofReal_le_ofReal hterm))
  rw [hardySq_eval_eq_circleAverage, ← normSqH, ← ENNReal.ofReal_mul hA.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfin
  have h1 := mul_le_mul_of_nonneg_left
    (one_le_normSqH_X_pow_sub_C (Nat.pos_of_ne_zero hnN) (s ^ n)) hA.le
  rw [← hp, mul_one] at h1
  have h2 : 8 / (m : ℝ) < A := by
    rw [div_lt_iff₀ hm0, mul_comm]
    exact (div_lt_iff₀ hA).1 hm
  linarith

/-- Example (iii) is false as it is printed, with the only condition `0 < αₙ < 1 - γ/n`. -/
theorem example_iii_printed_false {γ : ℝ} (hγ : 0 < γ) :
    ∃ α : ℕ → ℝ, (∀ n, 0 < α n) ∧ (∀ n : ℕ, γ < n → α n < 1 - γ / n) ∧
      ¬ IsMZHardy (exampleSet γ α) := by
  set α : ℕ → ℝ := fun n ↦
    if 2 * γ < n then 1 - 2 * γ / n else if γ < n then (1 - γ / n) / 2 else 1 / 2 with hαdef
  have hbig : ∀ n : ℕ, 2 * γ < n → 0 < 2 * γ / n ∧ 2 * γ / n < 1 := fun n hn ↦ by
    have hn0 : (0 : ℝ) < n := by linarith
    exact ⟨div_pos (by linarith) hn0, (div_lt_one hn0).2 hn⟩
  have hmid : ∀ n : ℕ, γ < n → 0 < γ / n ∧ γ / n < 1 := fun n hn ↦ by
    have hn0 : (0 : ℝ) < n := by linarith
    exact ⟨div_pos hγ hn0, (div_lt_one hn0).2 hn⟩
  have hα : ∀ n, 0 < α n ∧ α n < 1 := by
    intro n
    simp only [hαdef]
    split_ifs with h1 h2
    · have := hbig n h1
      constructor <;> linarith
    · have := hmid n h2
      constructor <;> linarith
    · norm_num
  refine ⟨α, fun n ↦ (hα n).1, fun n hn ↦ ?_, fun h ↦ ?_⟩
  · have := hmid n hn
    simp only [hαdef, hn, ite_true]
    split_ifs with h1
    · have h2 : 2 * γ / n = 2 * (γ / n) := by ring
      linarith
    · linarith
  obtain ⟨a, ha1, ha⟩ := (example_iii_iff hγ (fun n ↦ (hα n).1) fun n ↦ (hα n).2).1 h
  have hlim : Tendsto (fun n : ℕ ↦ 1 - 2 * γ / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 * γ)).const_sub 1
  obtain ⟨n, h1, h2, h3⟩ := ((hlim.eventually_const_lt ha1).and
    (ha.and (eventually_natCast_gt (2 * γ)))).exists
  simp only [hαdef, h3, ite_true] at h2
  linarith

/-- The weak limit in the disc of the family of the example is `{0}` if `αₙ → 0`. -/
theorem example_weaklyConverges {γ : ℝ} {α : ℕ → ℝ}
    (hα0 : Tendsto α atTop (𝓝 0)) : WeaklyConverges (exampleSet γ α) {0} := by
  rw [weaklyConverges_iff]
  intro r hr ε hε
  have hs : Tendsto (fun n : ℕ ↦ 1 - γ / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat γ).const_sub 1
  have habs : Tendsto (fun n ↦ |α n|) atTop (𝓝 0) := by simpa using hα0.abs
  filter_upwards [hs.eventually_const_lt hr, habs.eventually_lt_const (lt_min hε one_pos)]
    with n hn hαn
  have hβ : dist (extraPt α n) 0 < ε := by
    rw [dist_zero_right, norm_extraPt]; exact hαn.trans_le (min_le_left _ _)
  refine ⟨fun a ha ↦ ⟨0, ⟨rfl, mem_ball_self one_pos⟩, ?_⟩, fun b hb ↦ ⟨extraPt α n, ⟨?_, ?_⟩, ?_⟩⟩
  · obtain ⟨ha, har⟩ := ha
    rw [exampleSet_eq] at ha
    rcases ha with ⟨k, rfl⟩ | rfl
    · rw [mem_closedBall_zero_iff, norm_circlePt] at har
      exact absurd (hn.trans_le ((le_abs_self _).trans har)) (lt_irrefl _)
    · exact hβ
  · exact Or.inr rfl
  · rw [mem_ball_zero_iff, norm_extraPt]; exact hαn.trans_le (min_le_right _ _)
  · rw [show b = 0 from hb.1]; exact hβ

/-- The set `{0}` is not PT-sampling. -/
theorem not_isPTSampling_singleton (a : ℝ) : ¬ IsPTSampling a {0} := by
  rintro ⟨c, hc, h⟩
  have hX := h _ (memHardy_eval X)
  have h1 : normSqH X = 1 := by
    rw [normSqH_eq_sum (m := 2) (natDegree_X_le.trans_lt one_lt_two)]
    simp [Finset.sum_range_succ, coeff_X]
  have h2 : ∀ θ : ℝ, (⨆ z ∈ stolzAngle a (circleMap 0 1 θ) ∩ {0}, ‖(X : ℂ[X]).eval z‖ₑ) = 0 := by
    intro θ
    refine le_antisymm (iSup₂_le fun z hz ↦ ?_) zero_le
    rw [show z = 0 from hz.2]
    simp
  simp only [h2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, lintegral_zero,
    mul_zero] at hX
  rw [hardySq_eval_eq_circleAverage, ← normSqH, h1, ENNReal.ofReal_one, mul_one,
    nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hX
  linarith

end MZPolynomials
