/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.CirclePolynomials.PlancherelPolya
public import MZPolynomials.Reflection

/-!
# From families on the circle to families for the Hardy space

Section 3.2 of the paper: Theorem 3.2 and Theorem 1.2.

## Implementation notes

Theorems 3.2 and 1.2 are both deduced from the private lemma `isMZHardy_of_torus`, which reduces
them to the statement `exists_mz_of_torus` on finite families of points, used only for large
degrees.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- The distance of the projections on the circle of two points away from `0`. -/
private lemma norm_circleProj_sub_le {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖circleProj a - circleProj b‖ ≤ 2 * ‖a - b‖ / ‖a‖ := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hac : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast ha'.ne'
  have hbc : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast hb'.ne'
  have e : circleProj a - circleProj b =
      (a - b) / ‖a‖ + b / ‖b‖ * (((‖b‖ - ‖a‖ : ℝ) : ℂ) / ‖a‖) := by
    rw [circleProj, circleProj, Complex.ofReal_sub]
    field_simp
    ring
  have h1 : ‖b / (‖b‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self hb'.ne']
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, h1, one_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real, norm_norm,
    ← add_div, two_mul]
  gcongr
  rw [Real.norm_eq_abs, norm_sub_rev]
  exact abs_norm_sub_norm_le _ _

/-- The points of `A_{γ/n}`, `2 γ < n`, have modulus at least `1/2`. -/
private lemma half_le_norm {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 2 * γ < n) {a : ℂ}
    (ha : a ∈ wideAnnulus γ n) : 1 / 2 ≤ ‖a‖ := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hx : γ / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
  exact le_trans (by linarith) ha.1

/-- The points of `A_{γ/n}`, `2 γ < n`, are within `2 γ / n` of the circle. -/
private lemma abs_norm_sub_one_le {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 2 * γ < n) {a : ℂ}
    (ha : a ∈ wideAnnulus γ n) : |‖a‖ - 1| ≤ 2 * γ / n := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hx : γ / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
  have hx0 : 0 ≤ γ / n := (div_pos hγ hn0).le
  have h : (1 - γ / n)⁻¹ ≤ 1 + 2 * (γ / n) := by
    rw [← one_div, div_le_iff₀ (by linarith)]
    nlinarith
  rw [mul_div_assoc, abs_le]
  have h1 := ha.1
  have h2 := ha.2.trans h
  constructor <;> linarith

/-- If every arc of length `1/n` contains at most `A` of the projections of points of `A_{γ/n}`,
then every disc of radius `1/n` contains at most `27 A` of the points. -/
private lemma ncard_ball_le_of_ncard_arc_le {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 2 * γ < n)
    {L : ℕ} {x : Fin L → ℂ} (hx : ∀ k, x k ∈ wideAnnulus γ n) {z : Fin L → Circle}
    (hz : ∀ k, (z k : ℂ) = circleProj (x k)) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ t, ({j | z j ∈ Circle.exp '' Ioo t (t + 1 / n)}.ncard : ℝ) ≤ A) (w : ℂ) :
    ({j | x j ∈ ball w (1 / n)}.ncard : ℝ) ≤ 27 * A := by
  have hn0 : (0 : ℝ) < n := by linarith
  rcases {j | x j ∈ ball w (1 / n)}.eq_empty_or_nonempty with he | ⟨j₀, hj₀⟩
  · rw [he, ncard_empty, Nat.cast_zero]
    positivity
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (z j₀)
  have hsub : {j | x j ∈ ball w (1 / n)} ⊆
      {j | z j ∈ Circle.exp '' Ioo (θ - 13 / n) (θ - 13 / n + 26 / n)} := fun j hj ↦ by
    have h0 : ∀ k, x k ≠ 0 := fun k ↦
      norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (half_le_norm hγ hn (hx k)))
    have h3 : ‖x j₀ - x j‖ ≤ 2 / n := by
      rw [← dist_eq_norm, show (2 : ℝ) / n = 1 / n + 1 / n by ring]
      exact (dist_triangle_right _ _ w).trans (add_le_add (le_of_lt hj₀) (le_of_lt hj))
    have h4 : ‖(z j₀ : ℂ) - z j‖ ≤ 8 / n := by
      rw [hz, hz]
      refine (norm_circleProj_sub_le (h0 _) (h0 _)).trans ?_
      have h5 := half_le_norm hγ hn (hx j₀)
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) h5)]
      calc 2 * ‖x j₀ - x j‖ ≤ 8 / n * (1 / 2) := by
            rw [show (8 : ℝ) / n * (1 / 2) = 2 * (2 / n) by ring]; gcongr
        _ ≤ 8 / n * ‖x j₀‖ := by gcongr
    obtain ⟨t, ht, hzt⟩ := AnalysisToolkit.exists_eq_mul_circleExp_of_norm_le h4
    have h6 : Real.pi / 2 * (8 / n) < 13 / n := by
      rw [show Real.pi / 2 * (8 / n) = 4 * Real.pi / n by ring]
      exact div_lt_div_of_pos_right (by linarith [Real.pi_lt_d2]) hn0
    obtain ⟨h7, h8⟩ := abs_lt.1 (ht.trans_lt h6)
    have h9 : θ - 13 / n + 26 / n = θ + 13 / n := by ring
    refine ⟨θ + t, ⟨by linarith, by linarith⟩, ?_⟩
    rw [Circle.exp_add, hθ, ← hzt]
  refine (Nat.cast_le.2 (ncard_le_ncard hsub (toFinite _))).trans ?_
  have h := AnalysisToolkit.ncard_arc_le_mul (z := z) (L := 26 / n) (L' := 1 / n) (A := A)
    (N := 27) (by rw [Nat.cast_ofNat, mul_one_div]; gcongr; norm_num) hA (θ - 13 / n)
  simpa using h

/-- The upper inequality in the proof of Theorem 3.2, for finite families of points of `A_{γ/n}`:
it follows from the upper inequality for the projections on the circle. -/
theorem exists_upper_of_torus {γ : ℝ} (hγ : 0 < γ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 * γ < n → ∀ (L : ℕ) (x : Fin L → ℂ),
      (∀ k, x k ∈ wideAnnulus γ n) →
      (∀ p : ℂ[X], p.natDegree ≤ n → ∑ k, ‖p.eval (circleProj (x k))‖ ^ 2 / n ≤
        B * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1) →
      ∀ p : ℂ[X], p.natDegree ≤ n → ∑ k, ‖p.eval (x k)‖ ^ 2 / n ≤
        C * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 := by
  obtain ⟨C₁, hC₁, harc⟩ :=
    AnalysisToolkit.exists_ncard_arc_le_of_sum_norm_eval_rpow_le (p := 2) two_pos
  obtain ⟨C₄, hC₄, hball⟩ :=
    AnalysisToolkit.exists_sum_norm_eval_rpow_le_of_ncard_ball_le (p := 2) two_pos
      (γ := 2 * γ) (by positivity)
  set B' := max B 0
  have : 0 ≤ B' := le_max_right _ _
  refine ⟨C₄ * (27 * (C₁ * B')) + 1, by positivity, fun n hn L x hx htor p hp ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : 1 ≤ n := Nat.cast_pos.1 hn0
  have h0 : ∀ k, x k ≠ 0 := fun k ↦
    norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (half_le_norm hγ hn (hx k)))
  have hz : ∀ k, circleProj (x k) ∈ Submonoid.unitSphere ℂ := fun k ↦ by
    change circleProj (x k) ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, circleProj, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 (h0 k))]
  set z : Fin L → Circle := fun k ↦ ⟨circleProj (x k), hz k⟩
  have hI : ∀ q : ℂ[X], 0 ≤ Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ 2) 0 1 := fun q ↦
    Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ sq_nonneg _
  have harcs : ∀ t, ({j | z j ∈ Circle.exp '' Ioo t (t + 1 / n)}.ncard : ℝ) ≤ C₁ * B' := by
    intro t
    refine (harc n hn1 z (B' * n) (fun q hq ↦ ?_) t).trans_eq (by field_simp)
    simp only [Real.rpow_two]
    have h := htor q hq
    rw [← Finset.sum_div, div_le_iff₀ hn0] at h
    refine h.trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0.le) (hI q)
  have h := hball n hn1 x (27 * (C₁ * B')) (fun j ↦ abs_norm_sub_one_le hγ hn (hx j))
    (ncard_ball_le_of_ncard_arc_le hγ hn hx (fun _ ↦ rfl) (by positivity) harcs) p hp
  simp only [Real.rpow_two] at h
  rw [← Finset.sum_div, div_le_iff₀ hn0]
  refine h.trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (hI p)) hn0.le

/-- Theorem 3.2 for finite families of points, where points may be repeated. -/
theorem exists_mz_of_torus {γ : ℝ} (hγ : 0 < γ) {A : ℝ} (hA : 0 < A) (B : ℝ) :
    ∃ A' B' : ℝ, 0 < A' ∧ 0 < B' ∧ ∀ n : ℕ, 4 * γ < n → ∀ (L : ℕ) (x : Fin L → ℂ),
      (∀ k, x k ∈ wideAnnulus γ n) →
      (∀ p : ℂ[X], p.natDegree ≤ n →
        A * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 ≤
            ∑ k, ‖p.eval (circleProj (x k))‖ ^ 2 / n ∧
          ∑ k, ‖p.eval (circleProj (x k))‖ ^ 2 / n ≤
            B * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1) →
      ∀ p : ℂ[X], p.natDegree ≤ n →
        A' * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 ≤
            ∑ k, ‖p.eval (x k)‖ ^ 2 / ‖hardyKernelN n (x k) (x k)‖ ∧
          ∑ k, ‖p.eval (x k)‖ ^ 2 / ‖hardyKernelN n (x k) (x k)‖ ≤
            B' * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 := by
  obtain ⟨C, hC, hup⟩ := exists_upper_of_torus hγ B
  set c₁ := (1 - Real.exp (-(2 * γ))) / (2 * γ)
  set c₂ := Real.exp (4 * γ) / γ
  have hc₁0 : 0 < c₁ := by
    refine div_pos (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))) (by positivity)
  have hc₂0 : 0 < c₂ := by positivity
  refine ⟨A * Real.exp (-(8 * γ / 3)) / c₂, C / c₁, by positivity, by positivity,
    fun n hn L x hx htor p hp ↦ ?_⟩
  have hn2 : 2 * γ < n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hK : ∀ k, c₁ * n ≤ ‖hardyKernelN n (x k) (x k)‖ ∧
      ‖hardyKernelN n (x k) (x k)‖ ≤ c₂ * n := fun k ↦ lemma3_1 hγ hn2 (hx k)
  have hK0 : ∀ k, 0 < ‖hardyKernelN n (x k) (x k)‖ := fun k ↦
    one_pos.trans_le (one_le_norm_hardyKernelN_self n (x k))
  constructor
  · obtain ⟨q, hq, hlow, hval⟩ := exists_limit_polynomial hγ hn hp
    have h1 : A * Real.exp (-(8 * γ / 3)) * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 ≤
        ∑ k, ‖p.eval (x k)‖ ^ 2 / n := by
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left hlow hA.le).trans ((htor q hq).1.trans ?_)
      gcongr with k
      exact hval _ (hx k)
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₂0, Finset.sum_mul]
    refine h1.trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hn0 (hK0 k), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK k).2 (sq_nonneg _)
  · have h2 := hup n hn2 L x hx (fun q hq ↦ (htor q hq).2) p hp
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₁0, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) h2
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (hK0 k) hn0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK k).1 (sq_nonneg _)

/-- A sum of the torus weights over a finite set, in `ℝ≥0∞`. -/
private lemma tsum_coe_finset_div {n : ℕ} (hn : 0 < n) (s : Finset ℂ) (f : ℂ → ℂ) :
    ∑' a : (s : Set ℂ), ‖f a‖ₑ ^ 2 / (n : ℝ≥0∞) = ENNReal.ofReal (∑ a ∈ s, ‖f a‖ ^ 2 / n) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [Finset.tsum_subtype' s fun a ↦ ‖f a‖ₑ ^ 2 / (n : ℝ≥0∞),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.ofReal_div_of_pos hn0, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ENNReal.ofReal_natCast]

/-- Theorem 3.2, where the finite families of points are only given for large degrees. -/
private lemma isMZHardy_of_torus {Λ T : ℕ → Set ℂ} {γ : ℝ} (hγ : 0 < γ) (h : IsMZTorus T)
    (N : ℕ) (hΛ : ∀ n ≥ N, (T n).Finite → ∃ s : Finset ℂ,
      (s : Set ℂ) = Λ n ∧ (s : Set ℂ) ⊆ wideAnnulus γ n ∧ InjOn circleProj s ∧
        circleProj '' s = T n) : IsMZHardy Λ := by
  obtain ⟨-, A, B, hA, -, n₀, htor⟩ := h
  obtain ⟨A', B', hA', hB', hmz⟩ := exists_mz_of_torus hγ hA B
  refine ⟨A', B', hA', hB', max (max n₀ N) (⌊4 * γ⌋₊ + 1), fun n hn ↦ ?_⟩
  have hn4 : 4 * γ < n := (Nat.lt_floor_add_one _).trans_le
    (by exact_mod_cast (le_max_right _ _).trans hn)
  have hnn₀ : n₀ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := lt_trans (by positivity) hn4
    exact_mod_cast this
  obtain ⟨s, hsΛ, hs, hinj, himg⟩ := hΛ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
    (htor n hnn₀).1
  refine ⟨hsΛ ▸ s.finite_toSet, fun p hp ↦ ?_⟩
  set x : Fin s.card → ℂ := fun k ↦ s.equivFin.symm k
  have hsum : ∀ g : ℂ → ℝ, ∑ k, g (x k) = ∑ a ∈ s, g a := fun g ↦ by
    rw [← Finset.sum_coe_sort s]
    exact Equiv.sum_comp s.equivFin.symm fun a ↦ g a
  have hproj : ∀ q : ℂ[X], q.natDegree ≤ n →
      A * Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ 2) 0 1 ≤
          ∑ k, ‖q.eval (circleProj (x k))‖ ^ 2 / n ∧
        ∑ k, ‖q.eval (circleProj (x k))‖ ^ 2 / n ≤
          B * Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ 2) 0 1 := fun q hq ↦ by
    classical
    have h := (htor n hnn₀).2 q hq
    rw [← himg, ← Finset.coe_image, tsum_coe_finset_div hn0 _ fun z ↦ q.eval z,
      Finset.sum_image hinj, ← hsum fun a ↦ ‖q.eval (circleProj a)‖ ^ 2 / n] at h
    have h0 : 0 ≤ ∑ k, ‖q.eval (circleProj (x k))‖ ^ 2 / n :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    refine ⟨(ENNReal.ofReal_le_ofReal_iff h0).1 h.1, ?_⟩
    rcases ENNReal.ofReal_le_ofReal_iff'.1 h.2 with h2 | h2
    · exact h2
    · have h3 := (ENNReal.ofReal_le_ofReal_iff h0).1 h.1
      have h4 : A * Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ 2) 0 1 ≤ 0 := h3.trans h2
      have h5 : Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ 2) 0 1 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right h4 hA)
          (Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ sq_nonneg _)
      rw [h5, mul_zero]
      exact h2
  have h := hmz n hn4 s.card x (fun k ↦ hs (s.equivFin.symm k).property) hproj p hp
  have hK : ∀ a ∈ s, hardyKernelN n a a ≠ 0 := fun a _ ↦
    norm_pos_iff.1 (one_pos.trans_le (one_le_norm_hardyKernelN_self n a))
  rw [← hsΛ, sampleSum_coe_finset s hK, hardySq_eval_eq_circleAverage,
    ← ENNReal.ofReal_mul hA'.le, ← ENNReal.ofReal_mul hB'.le,
    ← hsum fun a ↦ ‖p.eval a‖ ^ 2 / ‖hardyKernelN n a a‖]
  exact ⟨ENNReal.ofReal_le_ofReal h.1, ENNReal.ofReal_le_ofReal h.2⟩

/-- **Theorem 3.2**: if the points of `Λₙ` are in `A_{γ/n}`, the projection on the circle is
one-to-one on `Λₙ`, and the projected family is a Marcinkiewicz–Zygmund family for `𝒫ₙ` in `L²(𝕋)`,
then `(Λₙ)` is a Marcinkiewicz–Zygmund family for `𝒫ₙ` in `H²(𝔻)`. -/
theorem theorem3_2 {Λ : ℕ → Set ℂ} {γ : ℝ} (hγ : 0 < γ)
    (hΛ : ∀ n : ℕ, γ < n → Λ n ⊆ wideAnnulus γ n) (hinj : ∀ n : ℕ, γ < n → InjOn circleProj (Λ n))
    (h : IsMZTorus fun n ↦ circleProj '' Λ n) : IsMZHardy Λ := by
  refine isMZHardy_of_torus hγ h (⌊γ⌋₊ + 1) fun n hn hfin ↦ ?_
  have hγn : γ < n := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hn)
  have hΛf : (Λ n).Finite := hfin.of_finite_image (hinj n hγn)
  refine ⟨hΛf.toFinset, hΛf.coe_toFinset, ?_, ?_, ?_⟩ <;> rw [hΛf.coe_toFinset]
  exacts [hΛ n hγn, hinj n hγn]

/-- **Theorem 1.2**: moving the points `e^{iν}` of a Marcinkiewicz–Zygmund family for `𝒫ₙ` in
`L²(𝕋)` to points `ρ e^{iν}`, `1 - γ/n ≤ ρ < 1`, gives a Marcinkiewicz–Zygmund family for `𝒫ₙ` in
`H²(𝔻)`. -/
theorem theorem1_2 {L : ℕ → ℕ} {ν : ∀ n, Fin (L n) → ℝ}
    (hν : ∀ n, Function.Injective fun k ↦ Circle.exp (ν n k))
    (h : IsMZTorus fun n ↦ range fun k ↦ (Circle.exp (ν n k) : ℂ)) {γ : ℝ} (hγ : 0 < γ)
    {ρ : ∀ n, Fin (L n) → ℝ}
    (hρ : ∀ n : ℕ, γ < n → ∀ k : Fin (L n), 1 - γ / n ≤ ρ n k ∧ ρ n k < 1) :
    (∀ n : ℕ, γ < n → (range fun k ↦ (ρ n k : ℂ) * Circle.exp (ν n k)) ⊆ annulus γ n) ∧
      IsMZHardy fun n ↦ range fun k ↦ (ρ n k : ℂ) * Circle.exp (ν n k) := by
  have hpos : ∀ n : ℕ, γ < n → ∀ k, 0 < ρ n k := fun n hn k ↦ by
    have hn0 : (0 : ℝ) < n := hγ.trans hn
    have : γ / n < 1 := (div_lt_one hn0).2 hn
    linarith [(hρ n hn k).1]
  have hnorm : ∀ n : ℕ, γ < n → ∀ k, ‖(ρ n k : ℂ) * Circle.exp (ν n k)‖ = ρ n k := fun n hn k ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos n hn k).le, Circle.norm_coe, mul_one]
  have hann : ∀ n : ℕ, γ < n →
      (range fun k ↦ (ρ n k : ℂ) * Circle.exp (ν n k)) ⊆ annulus γ n := fun n hn ↦ by
    rintro _ ⟨k, rfl⟩
    simp only [annulus, mem_ofPred_eq, hnorm n hn k]
    exact hρ n hn k
  have hproj : ∀ n : ℕ, γ < n → ∀ k,
      circleProj ((ρ n k : ℂ) * Circle.exp (ν n k)) = Circle.exp (ν n k) := fun n hn k ↦ by
    rw [circleProj, hnorm n hn k,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (hpos n hn k).ne')]
  refine ⟨hann, isMZHardy_of_torus hγ h (⌊γ⌋₊ + 1) fun n hn _ ↦ ?_⟩
  have hγn : γ < n := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hn)
  classical
  refine ⟨Finset.univ.image fun k ↦ (ρ n k : ℂ) * Circle.exp (ν n k), by simp, ?_, ?_, ?_⟩ <;>
    rw [Finset.coe_image, Finset.coe_univ, image_univ]
  · refine (hann n hγn).trans fun z hz ↦ ⟨hz.1, hz.2.le.trans ?_⟩
    have hn0 : (0 : ℝ) < n := hγ.trans hγn
    have h1 : γ / n < 1 := (div_lt_one hn0).2 hγn
    have h2 : 0 < γ / n := div_pos hγ hn0
    exact (one_le_inv₀ (by linarith)).2 (by linarith)
  · rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hjk
    rw [hproj n hγn, hproj n hγn] at hjk
    rw [hν n (Circle.coe_injective hjk)]
  · rw [← range_comp]
    exact congrArg range (funext fun k ↦ hproj n hγn k)

end MZPolynomials
