/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZPolynomials.HardyKernels

/-!
# Reflection of the zeros of a polynomial

Lemma 3.3 of the paper, and its iteration in the proof of Theorem 3.2.

The polynomial (37) is built as a product over the multiset of the roots of `p`, one factor for each
root, and all its properties are proved factor by factor (`exists_minimum_phase`). Composed with a
dilation it gives Lemma 3.3 (`lemma3_3`); iterating and extracting a convergent subsequence of the
coefficients gives the limit polynomial on the circle (`exists_limit_polynomial`). The file also
contains some facts on `circleProj`, on `A_{γ/n}` and on `𝒫ₙ ⊆ H²` used in the later modules.

For the leading coefficient missing in (37) see E-15 in `NOTEBOOK.md`, and for the inclusions
`Λₙ⁽ˡ⁾ ⊆ 𝔻` in the proofs of Lemma 3.3 and Theorem 3.2 see E-14.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- The projection on the circle does not change under multiplication by a positive number. -/
theorem circleProj_ofReal_mul {t : ℝ} (ht : 0 < t) (a : ℂ) : circleProj (t * a) = circleProj a := by
  rw [circleProj, circleProj, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le,
    Complex.ofReal_mul, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 ht.ne')]

/-- The points of the circle are their own projections. -/
theorem circleProj_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : circleProj z = z := by
  rw [circleProj, hz, Complex.ofReal_one, div_one]

/-- The projection of a point other than `0` is on the circle. -/
theorem norm_circleProj {a : ℂ} (ha : a ≠ 0) : ‖circleProj a‖ = 1 := by
  rw [circleProj, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 ha)]

/-- The points of `A_{γ/n}`, `2 γ < n`, have modulus at least `1/2`. -/
theorem half_le_norm_of_mem_wideAnnulus {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 2 * γ < n) {a : ℂ}
    (ha : a ∈ wideAnnulus γ n) : 1 / 2 ≤ ‖a‖ := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hx : γ / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
  exact le_trans (by linarith) ha.1

/-- The points of `A_{γ/n}`, `2 γ < n`, are not `0`. -/
theorem ne_zero_of_mem_wideAnnulus {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 2 * γ < n) {a : ℂ}
    (ha : a ∈ wideAnnulus γ n) : a ≠ 0 :=
  norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (half_le_norm_of_mem_wideAnnulus hγ hn ha))

/-- The kernel of `𝒫ₙ` does not vanish on the diagonal. -/
theorem hardyKernelN_self_ne_zero (n : ℕ) (z : ℂ) : hardyKernelN n z z ≠ 0 :=
  norm_pos_iff.1 (one_pos.trans_le (one_le_norm_hardyKernelN_self n z))

/-- Parseval's identity on the unit circle for a polynomial of degree at most `n`. -/
theorem circleAverage_norm_eval_sq_of_natDegree_le {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 =
      ∑ k ∈ Finset.range (n + 1), ‖p.coeff k‖ ^ 2 := by
  rw [circleAverage_norm_eval_sq]
  simp only [one_pow, mul_one]
  refine Finset.sum_subset (Finset.range_mono (by lia)) fun k _ hk ↦ ?_
  rw [coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hk), norm_zero,
    zero_pow two_ne_zero]

/-- The norm of `z - a` against that of `1 - ā z`. -/
private lemma sq_norm_sub_sub_sq_norm (a z : ℂ) :
    ‖z - a‖ ^ 2 - ‖1 - conj a * z‖ ^ 2 = (1 - ‖z‖ ^ 2) * (‖a‖ ^ 2 - 1) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im]
  ring

/-- The factor of the minimum phase polynomial that belongs to the root `a`. -/
private noncomputable def phaseFactor (a : ℂ) : ℂ[X] :=
  if ‖a‖ ≤ 1 then X - C a else 1 - C (conj a) * X

private lemma natDegree_phaseFactor_le (a : ℂ) : (phaseFactor a).natDegree ≤ 1 := by
  unfold phaseFactor
  split_ifs
  · exact natDegree_X_sub_C_le a
  · refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le

private lemma norm_eval_phaseFactor_of_norm_eq_one (a : ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(phaseFactor a).eval z‖ = ‖z - a‖ := by
  unfold phaseFactor
  split_ifs
  · simp
  · have h := sq_norm_sub_sub_sq_norm a z
    rw [hz, one_pow, sub_self, zero_mul, sub_eq_zero] at h
    simpa using ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h).symm

private lemma norm_le_one_of_eval_phaseFactor_eq_zero (a : ℂ) {z : ℂ}
    (hz : (phaseFactor a).eval z = 0) : ‖z‖ ≤ 1 := by
  unfold phaseFactor at hz
  split_ifs at hz with ha
  · rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hz
    rwa [hz]
  · rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_eq_zero] at hz
    have h := congrArg norm hz
    rw [norm_one, norm_mul, Complex.norm_conj] at h
    nlinarith [norm_nonneg z]

private lemma norm_eval_phaseFactor_le (a : ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(phaseFactor a).eval z‖ ≤ ‖z - a‖ := by
  unfold phaseFactor
  split_ifs with ha
  · simp
  · rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← sub_nonneg, sq_norm_sub_sub_sq_norm]
    have h1 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
    have h2 : 1 ≤ ‖a‖ ^ 2 := one_le_pow₀ (not_le.1 ha).le
    exact mul_nonneg (by linarith) (by linarith)

private lemma norm_eval_phaseFactor_le_inv (a : ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1) (hz0 : z ≠ 0) :
    ‖(phaseFactor a).eval z‖ ≤ ‖1 / conj z - a‖ := by
  have hcz : conj z ≠ 0 := by simpa using hz0
  have h1 : ‖1 - conj a * z‖ ≤ ‖1 / conj z - a‖ := by
    have e : 1 / conj z - a = conj (1 - conj a * z) / conj z := by
      rw [map_sub, map_one, map_mul, Complex.conj_conj]
      field_simp
    rw [e, norm_div, Complex.norm_conj, Complex.norm_conj]
    exact le_div_self (norm_nonneg _) (norm_pos_iff.2 hz0) hz
  unfold phaseFactor
  split_ifs with ha
  · refine le_trans ?_ h1
    rw [eval_sub, eval_X, eval_C, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← sub_nonpos, sq_norm_sub_sub_sq_norm]
    have h2 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
    have h3 : ‖a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · simpa using h1

private lemma norm_eval_C_mul_prod (c : ℂ) (s : Multiset ℂ) (f : ℂ → ℂ[X]) (z : ℂ) :
    ‖(C c * (s.map f).prod).eval z‖ = ‖c‖ * (s.map fun a ↦ ‖(f a).eval z‖).prod := by
  rw [eval_mul, eval_C, norm_mul, eval_multiset_prod, Multiset.map_map]
  congr 1
  rw [← normHom_apply, map_multiset_prod, Multiset.map_map]
  rfl

/-- The polynomial `p̃₁` of (37), with the zeros of `p` reflected into the closed disc: it has the
modulus of `p` on the circle, and (38) holds in the closed disc. -/
theorem exists_minimum_phase (p : ℂ[X]) :
    ∃ q : ℂ[X], q.natDegree ≤ p.natDegree ∧ (∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ = ‖p.eval z‖) ∧
      (∀ a ∈ q.roots, ‖a‖ ≤ 1) ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → ‖q.eval z‖ ≤ ‖p.eval z‖) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 0 → ‖q.eval z‖ ≤ ‖p.eval (1 / conj z)‖ := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨0, by simp⟩
  set c := p.leadingCoeff
  have hc0 : c ≠ 0 := leadingCoeff_ne_zero.2 hp
  have hpe : C c * (p.roots.map fun a ↦ X - C a).prod = p :=
    (IsAlgClosed.splits p).eq_prod_roots.symm
  have hpn : ∀ z : ℂ, ‖p.eval z‖ = ‖c‖ * (p.roots.map fun a ↦ ‖z - a‖).prod := fun z ↦ by
    conv_lhs => rw [← hpe]
    rw [norm_eval_C_mul_prod]
    simp
  refine ⟨C c * (p.roots.map phaseFactor).prod, ?_, fun z hz ↦ ?_, fun b hb ↦ ?_,
    fun z hz ↦ ?_, fun z hz hz0 ↦ ?_⟩
  · refine (natDegree_C_mul_le _ _).trans ((natDegree_multiset_prod_le _).trans ?_)
    rw [Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _ 1 fun x hx ↦ ?_).trans ?_
    · obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hx
      exact natDegree_phaseFactor_le a
    · simpa using p.card_roots'
  · rw [norm_eval_C_mul_prod, hpn]
    simp only [norm_eval_phaseFactor_of_norm_eq_one _ hz]
  · have h := (mem_roots'.1 hb).2
    rw [IsRoot, eval_mul, eval_C, mul_eq_zero, or_iff_right hc0, eval_multiset_prod,
      Multiset.prod_eq_zero_iff, Multiset.map_map] at h
    obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 h
    exact norm_le_one_of_eval_phaseFactor_eq_zero a ha
  · rw [norm_eval_C_mul_prod, hpn]
    gcongr
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ norm_nonneg _)
      fun a _ ↦ norm_eval_phaseFactor_le a hz
  · rw [norm_eval_C_mul_prod, hpn]
    gcongr
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ norm_nonneg _)
      fun a _ ↦ norm_eval_phaseFactor_le_inv a hz hz0

/-- The point `μ = (1 + γ/(3n)) λ` if `|λ| ≤ 1`, and `μ = (1 + γ/(3n)) / λ̄` if `|λ| > 1`, of Step 1
of the proof of Lemma 3.3. -/
noncomputable def movePoint (γ : ℝ) (n : ℕ) (a : ℂ) : ℂ :=
  if ‖a‖ ≤ 1 then ((1 + γ / (3 * n) : ℝ) : ℂ) * a else ((1 + γ / (3 * n) : ℝ) : ℂ) / conj a

/-- The new point is in the smaller annulus `A_{3γ/(4n)}`. -/
theorem movePoint_mem {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 4 * γ < n) {a : ℂ}
    (ha : a ∈ wideAnnulus γ n) : movePoint γ n a ∈ wideAnnulus (3 * γ / 4) n := by
  have hn0 : (0 : ℝ) < n := by linarith
  set x := γ / n with hx
  have hx0 : 0 < x := div_pos hγ hn0
  have hx4 : x < 1 / 4 := by rw [hx, div_lt_iff₀ hn0]; linarith
  have e1 : γ / (3 * n) = x / 3 := by rw [hx]; ring
  have e2 : 3 * γ / 4 / n = 3 * x / 4 := by rw [hx]; ring
  have key : ∀ r : ℝ, 1 - x ≤ r → r ≤ 1 →
      1 - 3 * x / 4 ≤ (1 + x / 3) * r ∧ (1 + x / 3) * r ≤ (1 - 3 * x / 4)⁻¹ := by
    intro r hr hr1
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 1 + x / 3 by linarith)]
    · refine (mul_le_of_le_one_right (by linarith) hr1).trans ?_
      rw [← one_div, le_div_iff₀ (by linarith)]
      nlinarith
  have ht : ‖((1 + x / 3 : ℝ) : ℂ)‖ = 1 + x / 3 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  obtain ⟨hal, hau⟩ := ha
  rw [← hx] at hal hau
  simp only [wideAnnulus, mem_ofPred_eq, movePoint, e1, e2]
  split_ifs with h1
  · rw [norm_mul, ht]
    exact key _ hal h1
  · rw [norm_div, Complex.norm_conj, ht, div_eq_mul_inv]
    refine key _ ?_ (inv_le_one_of_one_le₀ (not_le.1 h1).le)
    exact (le_inv_comm₀ (by linarith) (by linarith)).1 hau

/-- The new point has the same projection on the circle. -/
theorem circleProj_movePoint {γ : ℝ} (hγ : 0 < γ) (n : ℕ) {a : ℂ} (ha : a ≠ 0) :
    circleProj (movePoint γ n a) = circleProj a := by
  have hr : 0 < 1 + γ / (3 * n) := by positivity
  unfold movePoint
  split_ifs
  · exact circleProj_ofReal_mul hr a
  · have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
    have e : ((1 + γ / (3 * n) : ℝ) : ℂ) / conj a =
        (((1 + γ / (3 * n)) / ‖a‖ ^ 2 : ℝ) : ℂ) * a := by
      have hca : conj a ≠ 0 := by simpa using ha
      have : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast ha'.ne'
      rw [Complex.ofReal_div, Complex.ofReal_pow, ← Complex.mul_conj']
      field_simp
    rw [e]
    exact circleProj_ofReal_mul (by positivity) a

/-- **Lemma 3.3 (iii)** in a pointwise form: `p₁` is smaller at the new points than `p` at the old
ones, and its norm is comparable with that of `p`. -/
theorem exists_reflected {γ : ℝ} (hγ : 0 < γ) {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    ∃ q : ℂ[X], q.natDegree ≤ n ∧
      Real.exp (-(2 * γ / 3)) * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 ≤
        Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ 2) 0 1 ∧
      Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ 2) 0 1 ≤
        Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 ∧
      ∀ a : ℂ, ‖q.eval (movePoint γ n a)‖ ≤ ‖p.eval a‖ := by
  obtain ⟨q, hqdeg, hqs, -, hq1, hq2⟩ := exists_minimum_phase p
  have hq : q.natDegree ≤ n := hqdeg.trans hp
  set r : ℝ := 1 + γ / (3 * n) with hr
  have hr1 : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  have hev : ∀ z : ℂ, (q.comp (C ((r⁻¹ : ℝ) : ℂ) * X)).eval z = q.eval ((r⁻¹ : ℝ) * z) :=
    fun z ↦ by simp [eval_comp]
  have havg : Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ 2) 0 1 =
      Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 :=
    Real.circleAverage_congr_sphere fun z hz ↦ by
      rw [abs_one, mem_sphere_zero_iff_norm] at hz
      simp only [hqs z hz]
  have hdil := circleAverage_dilation hq (inv_nonneg.2 hr0.le) (inv_le_one_of_one_le₀ hr1)
  have hexp : Real.exp (-(2 * γ / 3)) ≤ r⁻¹ ^ (2 * n) := by
    rw [Real.exp_neg, inv_pow]
    refine inv_anti₀ (pow_pos hr0 _) ?_
    have h1 : r ≤ Real.exp (γ / (3 * n)) := by
      rw [hr, add_comm]; exact Real.add_one_le_exp _
    refine (pow_le_pow_left₀ hr0.le h1 _).trans ?_
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [mul_zero, Nat.cast_zero, zero_mul]
      positivity
    · have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
      exact le_of_eq (by push_cast; field_simp)
  refine ⟨q.comp (C ((r⁻¹ : ℝ) : ℂ) * X), ?_, ?_, ?_, fun a ↦ ?_⟩
  · refine natDegree_comp_le.trans ?_
    exact (Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans
      (by rwa [mul_one])
  · simp only [hev]
    refine le_trans ?_ hdil.1
    rw [havg]
    exact mul_le_mul_of_nonneg_right hexp
      (Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ sq_nonneg _)
  · simp only [hev]
    exact hdil.2.trans_eq havg
  · rw [hev, movePoint, ← hr, Complex.ofReal_inv]
    split_ifs with ha
    · rw [inv_mul_cancel_left₀ hrc]
      exact hq1 a ha
    · have ha1 : 1 < ‖a‖ := not_le.1 ha
      have ha0 : a ≠ 0 := norm_pos_iff.1 (one_pos.trans ha1)
      rw [div_eq_mul_inv, inv_mul_cancel_left₀ hrc]
      have h := hq2 (conj a)⁻¹ (by
        rw [norm_inv, Complex.norm_conj]; exact inv_le_one_of_one_le₀ ha1.le)
        (inv_ne_zero (by simpa using ha0))
      rwa [map_inv₀, Complex.conj_conj, one_div, inv_inv] at h

/-- **Lemma 3.3**. -/
theorem lemma3_3 {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 4 * γ < n) {s : Finset ℂ}
    (hs : (s : Set ℂ) ⊆ wideAnnulus γ n) (hinj : InjOn circleProj s) :
    ∃ t : Finset ℂ, (t : Set ℂ) ⊆ wideAnnulus (3 * γ / 4) n ∧ t.card = s.card ∧
      (∀ a ∈ s, ∃ b ∈ t, circleProj a = circleProj b) ∧
      ∀ p : ℂ[X], p.natDegree ≤ n → ∃ q : ℂ[X], q.natDegree ≤ n ∧
        Real.exp (-(2 * γ / 3)) * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 ≤
          Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ 2) 0 1 ∧
        (1 / n : ℝ) * ∑ b ∈ t, ‖q.eval b‖ ^ 2 ≤ (1 / n : ℝ) * ∑ a ∈ s, ‖p.eval a‖ ^ 2 := by
  have h0 : ∀ a ∈ s, a ≠ 0 := fun a ha ↦
    ne_zero_of_mem_wideAnnulus hγ (by linarith) (hs ha)
  have hmi : InjOn (movePoint γ n) s := fun a ha b hb hab ↦ by
    refine hinj ha hb ?_
    rw [← circleProj_movePoint hγ n (h0 a ha), hab, circleProj_movePoint hγ n (h0 b hb)]
  refine ⟨s.image (movePoint γ n), ?_, Finset.card_image_of_injOn hmi, fun a ha ↦ ?_,
    fun p hp ↦ ?_⟩
  · rw [Finset.coe_image]
    exact image_subset_iff.2 fun a ha ↦ movePoint_mem hγ hn (hs ha)
  · exact ⟨_, Finset.mem_image_of_mem _ ha, (circleProj_movePoint hγ n (h0 a ha)).symm⟩
  · obtain ⟨q, hq, h1, -, h3⟩ := exists_reflected hγ hp
    refine ⟨q, hq, h1, ?_⟩
    rw [Finset.sum_image hmi]
    gcongr with a
    exact h3 a

/-- The points of Step 2 of the proof of Theorem 3.2: `a` moved `l` times. -/
private noncomputable def movedPoint (γ : ℝ) (n : ℕ) (a : ℂ) : ℕ → ℂ
  | 0 => a
  | l + 1 => movePoint ((3 / 4) ^ l * γ) n (movedPoint γ n a l)

private lemma four_mul_geom_lt {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 4 * γ < n) (l : ℕ) :
    4 * ((3 / 4) ^ l * γ) < n := by
  have h : ((3 : ℝ) / 4) ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

private lemma movedPoint_mem {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 4 * γ < n) {a : ℂ}
    (ha : a ∈ wideAnnulus γ n) (l : ℕ) :
    movedPoint γ n a l ∈ wideAnnulus ((3 / 4) ^ l * γ) n := by
  induction l with
  | zero => simpa [movedPoint] using ha
  | succ l ih =>
    have e : (3 / 4 : ℝ) ^ (l + 1) * γ = 3 * ((3 / 4) ^ l * γ) / 4 := by ring
    rw [e]
    exact movePoint_mem (by positivity) (four_mul_geom_lt hγ hn l) ih

private lemma circleProj_movedPoint {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 4 * γ < n) {a : ℂ}
    (ha : a ∈ wideAnnulus γ n) (l : ℕ) : circleProj (movedPoint γ n a l) = circleProj a := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have h0 := ne_zero_of_mem_wideAnnulus (γ := (3 / 4) ^ l * γ) (by positivity)
      (by linarith [four_mul_geom_lt hγ hn l, show 0 < (3 / 4) ^ l * γ by positivity])
      (movedPoint_mem hγ hn ha l)
    rw [movedPoint, circleProj_movePoint (by positivity) n h0, ih]

private lemma tendsto_movedPoint {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 4 * γ < n) {a : ℂ}
    (ha : a ∈ wideAnnulus γ n) : Tendsto (movedPoint γ n a) atTop (𝓝 (circleProj a)) := by
  have hx : Tendsto (fun l : ℕ ↦ 1 - (3 / 4) ^ l * γ / n) atTop (𝓝 1) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num)).mul_const γ).div_const (n : ℝ)
    simpa using h.const_sub 1
  have hnorm : Tendsto (fun l ↦ ‖movedPoint γ n a l‖) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hx (by simpa using hx.inv₀ one_ne_zero)
      (fun l ↦ (movedPoint_mem hγ hn ha l).1) fun l ↦ (movedPoint_mem hγ hn ha l).2
  have e : movedPoint γ n a = fun l ↦ (‖movedPoint γ n a l‖ : ℂ) * circleProj a := by
    funext l
    have h0 := ne_zero_of_mem_wideAnnulus (γ := (3 / 4) ^ l * γ) (by positivity)
      (by linarith [four_mul_geom_lt hγ hn l, show 0 < (3 / 4) ^ l * γ by positivity])
      (movedPoint_mem hγ hn ha l)
    rw [← circleProj_movedPoint hγ hn ha l, circleProj,
      mul_div_cancel₀ _ (by simpa using h0)]
  rw [e]
  simpa using ((Complex.continuous_ofReal.tendsto 1).comp hnorm).mul_const (circleProj a)

/-- Parseval's identity with the sum over `Fin (n + 1)`. -/
private lemma circleAverage_eq_sum_fin {q : ℂ[X]} {n : ℕ} (hq : q.natDegree ≤ n) :
    Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ 2) 0 1 = ∑ i : Fin (n + 1), ‖q.coeff i‖ ^ 2 := by
  rw [circleAverage_norm_eval_sq_of_natDegree_le hq,
    Fin.sum_univ_eq_sum_range fun i ↦ ‖q.coeff i‖ ^ 2]

private lemma eval_eq_sum_fin {q : ℂ[X]} {n : ℕ} (hq : q.natDegree ≤ n) (z : ℂ) :
    q.eval z = ∑ i : Fin (n + 1), q.coeff i * z ^ (i : ℕ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq),
    Fin.sum_univ_eq_sum_range fun i ↦ q.coeff i * z ^ i]

/-- The polynomials `p_l` of Step 2 of the proof of Theorem 3.2. -/
private lemma exists_iterate {γ : ℝ} (hγ : 0 < γ) {n : ℕ} {p : ℂ[X]}
    (hp : p.natDegree ≤ n) (l : ℕ) :
    ∃ q : ℂ[X], q.natDegree ≤ n ∧
      Real.exp (-(2 / 3 * ∑ j ∈ Finset.range l, (3 / 4) ^ j * γ)) *
          Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 ≤
        Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ 2) 0 1 ∧
      Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ 2) 0 1 ≤
        Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 ∧
      ∀ a ∈ wideAnnulus γ n, ‖q.eval (movedPoint γ n a l)‖ ≤ ‖p.eval a‖ := by
  induction l with
  | zero => exact ⟨p, hp, by simp, le_rfl, fun a _ ↦ le_rfl⟩
  | succ l ih =>
    obtain ⟨q, hq, h1, h2, h3⟩ := ih
    obtain ⟨q', hq', h1', h2', h3'⟩ :=
      exists_reflected (γ := (3 / 4) ^ l * γ) (by positivity) hq
    refine ⟨q', hq', le_trans ?_ h1', h2'.trans h2, fun a ha ↦ (h3' _).trans (h3 a ha)⟩
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
    rw [← mul_assoc, ← Real.exp_add, Finset.sum_range_succ]
    ring_nf

/-- The limit polynomial `p_∞` in the proof of Theorem 3.2: it is smaller at the projected points
than `p` at the points of `A_{γ/n}`, and `‖p_∞‖² ≥ e^{-8γ/3} ‖p‖²`. -/
theorem exists_limit_polynomial {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 4 * γ < n) {p : ℂ[X]}
    (hp : p.natDegree ≤ n) :
    ∃ q : ℂ[X], q.natDegree ≤ n ∧
      Real.exp (-(8 * γ / 3)) * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 ≤
        Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ 2) 0 1 ∧
      ∀ a ∈ wideAnnulus γ n, ‖q.eval (circleProj a)‖ ≤ ‖p.eval a‖ := by
  choose P hPdeg hPlow hPup hPval using exists_iterate hγ hp
  set I := Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1
  have hI0 : 0 ≤ I := Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ sq_nonneg _
  set v : ℕ → Fin (n + 1) → ℂ := fun l i ↦ (P l).coeff i
  have hbdd : ∀ l, v l ∈ closedBall (0 : Fin (n + 1) → ℂ) √I := fun l ↦ by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    refine fun i ↦ Real.le_sqrt_of_sq_le ?_
    refine le_trans ?_ (hPup l)
    rw [circleAverage_eq_sum_fin (hPdeg l)]
    exact Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ ‖(P l).coeff i‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  obtain ⟨c, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded isBounded_closedBall hbdd
  rw [tendsto_pi_nhds] at hlim
  set q : ℂ[X] := ∑ i : Fin (n + 1), C (c i) * X ^ (i : ℕ) with hqdef
  have hq : q.natDegree ≤ n := natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)
  have hqc : ∀ i : Fin (n + 1), q.coeff i = c i := fun i ↦ by
    simp only [hqdef, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  refine ⟨q, hq, ?_, fun a ha ↦ ?_⟩
  · have htend : Tendsto (fun k ↦ Real.circleAverage (fun z ↦ ‖(P (φ k)).eval z‖ ^ 2) 0 1)
        atTop (𝓝 (Real.circleAverage (fun z ↦ ‖q.eval z‖ ^ 2) 0 1)) := by
      simp only [circleAverage_eq_sum_fin (hPdeg _), circleAverage_eq_sum_fin hq, hqc]
      exact tendsto_finsetSum _ fun i _ ↦ (hlim i).norm.pow 2
    refine ge_of_tendsto' htend fun k ↦ le_trans ?_ (hPlow (φ k))
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hI0
    have hsum : ∑ j ∈ Finset.range (φ k), (3 / 4 : ℝ) ^ j ≤ 4 := by
      rw [geom_sum_eq (by norm_num)]
      have h0 : (0 : ℝ) ≤ (3 / 4) ^ φ k := by positivity
      rw [div_le_iff_of_neg (by norm_num)]
      linarith
    rw [← Finset.sum_mul]
    nlinarith
  · have hz := (tendsto_movedPoint hγ hn ha).comp hφ.tendsto_atTop
    have htend : Tendsto (fun k ↦ (P (φ k)).eval (movedPoint γ n a (φ k))) atTop
        (𝓝 (q.eval (circleProj a))) := by
      simp only [eval_eq_sum_fin (hPdeg _), eval_eq_sum_fin hq, hqc]
      exact tendsto_finsetSum _ fun i _ ↦ (hlim i).mul (hz.pow _)
    exact le_of_tendsto' htend.norm fun k ↦ hPval (φ k) a ha

end MZPolynomials
