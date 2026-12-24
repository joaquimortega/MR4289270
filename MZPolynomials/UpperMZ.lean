/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZPolynomials.Separation

/-!
# The upper Marcinkiewicz–Zygmund inequality in the Bergman space

Section 2.3 of the paper, second part: Proposition 2.7, Corollary 2.8 and Theorem 2.9. The constants
only depend on `γ` and on the upper bound `B`; the statements are for one set `Λ` and one degree
`n`, and the constants do not depend on them.

## Implementation notes

* For the finitely many small degrees, which the paper does not mention, the bound
  `#Λ ≤ B (n + 1)` of `encard_le_mul_of_upperMZAt` is used.
* Corollary 2.8 follows the proof of the paper with the radius `1/5` in place of `1/3`
  (NOTEBOOK: with `1/3` the inclusion `Δ(z, 1/3) ⊆ B(z, (1 - |z|)/2)` is not true).
* In the proof of Theorem 2.9, (ii) ⇒ (i), the discs `B(λ, 1/n)` are contained in `B(0, 1 + 1/n)`,
  not in the unit disc as the paper says (NOTEBOOK).
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- A short proof of Corollary 2.8, with an explicit constant: the sum of the upper inequalities for
an orthonormal basis of `𝒫ₙ` gives `#Λ ≤ B dim 𝒫ₙ`. -/
theorem encard_le_mul_of_upperMZAt {B : ℝ} {n : ℕ} {Λ : Set ℂ} (h : UpperMZAt B n Λ) :
    (Λ.encard : ℝ≥0∞) ≤ ENNReal.ofReal B * (n + 1) := by
  set e : ℕ → ℂ[X] := fun k ↦ Polynomial.C ((√((k : ℝ) + 1) : ℝ) : ℂ) * X ^ k with he
  have heval : ∀ (k : ℕ) (a : ℂ), ‖(e k).eval a‖ₑ ^ 2 =
      ENNReal.ofReal (((k : ℝ) + 1) * ‖a‖ ^ (2 * k)) := by
    intro k a
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    congr 1
    simp only [he, eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm k]
  have hnorm : ∀ k, bergmanSq (fun z ↦ (e k).eval z) = 1 := by
    intro k
    have hk : (e k).natDegree = k := by
      refine natDegree_C_mul_X_pow k _ ?_
      rw [Complex.ofReal_ne_zero]
      positivity
    rw [bergmanSq_eval, hk, Finset.sum_eq_single k]
    · have : ‖(e k).coeff k‖ ^ 2 = (k : ℝ) + 1 := by
        simp only [he, coeff_C_mul_X_pow, ite_true, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sq_sqrt (by positivity)
      rw [this, div_self (by positivity), ENNReal.ofReal_one]
    · intro j _ hj
      simp [he, hj]
    · simp
  have hsum : ∀ a : ℂ, ∑ k ∈ Finset.range (n + 1),
      ‖(e k).eval a‖ₑ ^ 2 / ‖bergmanKernelN n a a‖ₑ = 1 := by
    intro a
    have hK : 0 < ‖bergmanKernelN n a a‖ :=
      one_pos.trans_le (one_le_norm_bergmanKernelN_self n a)
    simp only [div_eq_mul_inv, ← Finset.sum_mul, heval]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity, ← norm_bergmanKernelN_self,
      ofReal_norm]
    exact ENNReal.mul_inv_cancel (by simpa using hK.ne') (by simp)
  have htot : (Λ.encard : ℝ≥0∞) = ∑ k ∈ Finset.range (n + 1),
      sampleSum (bergmanKernelN n) Λ (fun z ↦ (e k).eval z) := by
    unfold sampleSum
    rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    simp only [hsum, ENNReal.tsum_set_one]
  rw [htot]
  refine (Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal B) fun k hk ↦ ?_).trans_eq ?_
  · have h' := h (e k) ((natDegree_C_mul_X_pow_le _ _).trans
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
    rwa [hnorm, mul_one] at h'
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm, Nat.cast_add, Nat.cast_one]

/-- The bound of `encard_le_mul_of_upperMZAt` for a part of `Λ`, with a real number on the right.
It takes care of the small degrees. -/
private theorem encard_le_ofReal_of_upperMZAt {B : ℝ} {n : ℕ} {Λ S : Set ℂ} (h : UpperMZAt B n Λ)
    (hS : S ⊆ Λ) : (S.encard : ℝ≥0∞) ≤ ENNReal.ofReal (B * (n + 1)) := by
  rw [ENNReal.ofReal_mul' (by positivity), ← Nat.cast_add_one, ENNReal.ofReal_natCast,
    Nat.cast_add_one]
  exact (ENat.toENNReal_le.2 (encard_le_encard hS)).trans (encard_le_mul_of_upperMZAt h)

/-! ### Auxiliary results -/

/-- Counting by one test polynomial: if `|p(a)|² / Kₙ(a, a) ≥ c` on a part `S` of `Λ`, then
`#S ≤ B ‖p‖² / c`. -/
private theorem encard_le_of_forall_le {B c N : ℝ} {n : ℕ} {Λ S : Set ℂ} (h : UpperMZAt B n Λ)
    (hS : S ⊆ Λ) {p : ℂ[X]} (hp : p.natDegree ≤ n) (hc : 0 < c) (hN : 0 ≤ N)
    (hnorm : bergmanSq (fun z ↦ p.eval z) = ENNReal.ofReal N)
    (hterm : ∀ a ∈ S, c ≤ ‖p.eval a‖ ^ 2 / ‖bergmanKernelN n a a‖) :
    (S.encard : ℝ≥0∞) ≤ ENNReal.ofReal (B * N / c) := by
  have h1 : ENNReal.ofReal c * (S.encard : ℝ≥0∞) ≤
      sampleSum (bergmanKernelN n) S (fun z ↦ p.eval z) := by
    refine mul_encard_le_sampleSum fun a ha ↦ ?_
    have hK : 0 < ‖bergmanKernelN n a a‖ :=
      one_pos.trans_le (one_le_norm_bergmanKernelN_self n a)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_div_of_pos hK]
    exact ENNReal.ofReal_le_ofReal (hterm a ha)
  have h2 := (h1.trans (sampleSum_mono hS)).trans (h p hp)
  rw [hnorm, ← ENNReal.ofReal_mul' hN] at h2
  rw [ENNReal.ofReal_div_of_pos hc,
    ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hc)) (Or.inl ENNReal.ofReal_ne_top),
    mul_comm]
  exact h2

/-- A bound for the number of points in `[0, ∞]` gives finiteness and a bound for `ncard`. -/
private theorem finite_and_ncard_le {S : Set ℂ} {M : ℝ} (hM : 0 ≤ M)
    (h : (S.encard : ℝ≥0∞) ≤ ENNReal.ofReal M) : S.Finite ∧ (S.ncard : ℝ) ≤ M := by
  have hfin : S.Finite := by
    rw [← Set.encard_lt_top_iff, ← ENat.toENNReal_lt]
    exact h.trans_lt (by simp)
  refine ⟨hfin, ?_⟩
  rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast] at h
  exact (ENNReal.ofReal_le_ofReal_iff hM).1 h

/-- A bound in `[0, ∞]` for the number of points gives a natural number bound. -/
private theorem encard_le_ceil {S : Set ℂ} {M : ℝ}
    (h : (S.encard : ℝ≥0∞) ≤ ENNReal.ofReal M) : S.encard ≤ (⌈M⌉₊ : ℕ∞) := by
  have h' : (S.encard : ℝ≥0∞) ≤ ((⌈M⌉₊ : ℕ∞) : ℝ≥0∞) := by
    refine h.trans ?_
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.le_ceil M)
  exact ENat.toENNReal_le.1 h'

/-- A set covered by at most `M` sets with at most `C` points each has at most `M C` points. -/
private theorem encard_le_of_subset_biUnion {T S : Set ℂ} {F : ℂ → Set ℂ} {M C : ℕ}
    (hS : S.encard ≤ M) (hF : ∀ s ∈ S, (F s).encard ≤ C) (hT : T ⊆ ⋃ s ∈ S, F s) :
    T.encard ≤ (M * C : ℕ) := by
  have hfin : S.Finite := finite_of_encard_le_coe hS
  have hcard : hfin.toFinset.card ≤ M := by
    rw [hfin.encard_eq_coe_toFinset_card] at hS
    exact_mod_cast hS
  calc T.encard ≤ (⋃ s ∈ hfin.toFinset, F s).encard :=
        encard_le_encard (by simpa only [hfin.mem_toFinset] using hT)
    _ ≤ ∑ s ∈ hfin.toFinset, (F s).encard := Finset.set_encard_biUnion_le _ _
    _ ≤ ∑ _s ∈ hfin.toFinset, (C : ℕ∞) :=
        Finset.sum_le_sum fun s hs ↦ hF s (hfin.mem_toFinset.1 hs)
    _ ≤ (M * C : ℕ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
        gcongr

/-- A subset of a disc of radius `r` in `ℂ` is covered by at most `(2r/δ + 1)²` discs of radius
`δ` centred at its points. -/
private theorem exists_net {T : Set ℂ} {δ r : ℝ} (hδ : 0 < δ) {z : ℂ} (hT : T ⊆ ball z r) :
    ∃ S ⊆ T, S.encard ≤ (⌊(2 * r / δ + 1) ^ 2⌋₊ : ℕ∞) ∧ T ⊆ ⋃ s ∈ S, ball s δ := by
  obtain ⟨S, hST, hsep, hcov⟩ := AnalysisToolkit.exists_subset_separated_cover (Γ := T) (d := dist)
    (fun a _ b _ ↦ dist_comm a b) (fun a _ ↦ dist_self a) hδ
  refine ⟨S, hST, ?_, fun x hx ↦ ?_⟩
  · have h := AnalysisToolkit.encard_inter_ball_le (Γ := S) hδ hsep z r
    rw [inter_eq_left.2 (hST.trans hT), Complex.finrank_real_complex] at h
    have hfin : S.Finite := by
      rw [← Set.encard_lt_top_iff, ← ENat.toENNReal_lt]
      exact h.trans_lt (by simp)
    rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h
    rw [← hfin.cast_ncard_eq]
    exact_mod_cast Nat.le_floor h
  · obtain ⟨y, hy, hxy⟩ := hcov x hx
    exact mem_biUnion hy hxy

/-- The disc `B(0, ρ)`, `ρ = 1 - 3/(2n)`, has hyperbolic area at most `2πn/3`. -/
private theorem hyperbolicArea_ball_le {n : ℕ} (hn : 3 < n) :
    AnalysisToolkit.hyperbolicArea (ball (0 : ℂ) (1 - 3 / (2 * n))) ≤
      ENNReal.ofReal (Real.pi * (2 * n / 3)) := by
  set ρ : ℝ := 1 - 3 / (2 * n) with hρ
  have hn' : (3 : ℝ) < n := by exact_mod_cast hn
  have h1 : 3 / (2 * (n : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h2 : 0 < 3 / (2 * (n : ℝ)) := by positivity
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  have hset : ball (0 : ℂ) ρ =
      {w ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr w 0 < ρ} := by
    ext w
    change w ∈ ball (0 : ℂ) ρ ↔ w ∈ ball (0 : ℂ) 1 ∧ TauCeti.pseudoHyperbolicExpr w 0 < ρ
    rw [← pseudoDist_eq]
    simp only [mem_ball_zero_iff, pseudoDist, map_zero, mul_zero, sub_zero, div_one]
    exact ⟨fun h ↦ ⟨h.trans hρ1, h⟩, fun h ↦ h.2⟩
  rw [hset, AnalysisToolkit.hyperbolicArea_setOf_pseudoHyperbolicExpr_lt (by simp) hρ0 hρ1]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
  have h3 : 0 < 1 - ρ ^ 2 := by nlinarith
  calc ρ ^ 2 / (1 - ρ ^ 2) ≤ 1 / (1 - ρ) := by
        rw [div_le_div_iff₀ h3 (by linarith)]
        nlinarith [mul_nonneg (sub_nonneg.2 hρ1.le) hρ0]
    _ = 2 * n / 3 := by
        rw [hρ, sub_sub_cancel, one_div_div]

/-- Points of `B_{1 - 3/n}` at pseudohyperbolic distance at least `1/5` from each other are at most
`66 n`: the hyperbolic discs of radius `1/10` are disjoint and contained in `B_{1 - 3/(2n)}`. -/
private theorem encard_separated_bulk_le {n : ℕ} (hn1 : 1 ≤ n) {Γ : Set ℂ} (hΓ : Γ ⊆ bulk 3 n)
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → (1 / 5 : ℝ) ≤ pseudoDist a b) :
    Γ.encard ≤ (66 * n : ℕ) := by
  by_cases hn : n ≤ 3
  · have : Γ = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz ↦ ?_
      have h1 : ‖z‖ < 1 - 3 / (n : ℝ) := hΓ hz
      have : (1 : ℝ) ≤ 3 / n := by
        rw [one_le_div (by exact_mod_cast hn1)]; exact_mod_cast hn
      linarith [norm_nonneg z]
    simp [this]
  replace hn : 3 < n := not_le.1 hn
  have : (3 : ℝ) < n := by exact_mod_cast hn
  have hnorm : ∀ z ∈ Γ, ‖z‖ < 1 := fun z hz ↦
    (show ‖z‖ < 1 - 3 / (n : ℝ) from hΓ hz).trans_le (sub_le_self _ (by positivity))
  have hdisj : Γ.PairwiseDisjoint fun a ↦ hypDisc a (1 / 10) := by
    intro a ha b hb hab
    refine Set.disjoint_left.2 fun w hwa hwb ↦ ?_
    have h1 := TauCeti.pseudoHyperbolicExpr_triangle (hnorm a ha) (hnorm b hb) hwa.1
    rw [TauCeti.pseudoHyperbolicExpr_comm a w, ← pseudoDist_eq, ← pseudoDist_eq,
      ← pseudoDist_eq] at h1
    linarith [hsep a ha b hb hab, hwa.2, hwb.2]
  have harea : ∀ a ∈ Γ, AnalysisToolkit.hyperbolicArea (hypDisc a (1 / 10)) =
      ENNReal.ofReal (Real.pi / 99) := by
    intro a ha
    have hset : hypDisc a (1 / 10) =
        {w ∈ ball (0 : ℂ) 1 | TauCeti.pseudoHyperbolicExpr w a < 1 / 10} := by
      ext w
      simp only [hypDisc, mem_ofPred_eq, mem_ball_zero_iff, pseudoDist_eq]
    rw [hset, AnalysisToolkit.hyperbolicArea_setOf_pseudoHyperbolicExpr_lt (hnorm a ha)
      (by norm_num) (by norm_num)]
    congr 1
    ring
  have hsub : ∀ a ∈ Γ, hypDisc a (1 / 10) ⊆ ball (0 : ℂ) (1 - 3 / (2 * n)) := by
    intro a ha z hz
    have h1 := hypDisc_subset_ball (hnorm a ha) (ρ := 1 / 10) (by norm_num) hz
    rw [mem_ball, dist_eq_norm] at h1
    have h2 : ‖a‖ < 1 - 3 / (n : ℝ) := hΓ ha
    have h3 : 3 / (2 * (n : ℝ)) = 3 / n / 2 := by ring
    have h4 : 0 < 3 / (n : ℝ) := by positivity
    have h5 := norm_le_norm_add_norm_sub' z a
    rw [mem_ball_zero_iff, h3]
    nlinarith [mul_nonneg (sub_nonneg.2 (hnorm a ha).le) (sub_nonneg.2 (hnorm a ha).le),
      norm_nonneg a]
  have hmeas : ∀ a ∈ Γ, MeasurableSet (hypDisc a (1 / 10)) := fun a _ ↦ by
    refine (measurableSet_lt (f := fun z : ℂ ↦ ‖z‖) (by fun_prop) measurable_const).inter
      (measurableSet_lt (f := fun z ↦ pseudoDist z a) ?_ measurable_const)
    unfold pseudoDist
    fun_prop
  have h := (AnalysisToolkit.encard_mul_le_measure AnalysisToolkit.hyperbolicArea hdisj hmeas hsub
    fun a ha ↦ (harea a ha).ge).trans (hyperbolicArea_ball_le hn)
  have h66 : ENNReal.ofReal (Real.pi * (2 * n / 3)) =
      ((66 * n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.pi / 99) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [h66, ENNReal.mul_le_mul_iff_left (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top] at h
  exact ENat.toENNReal_le.1 (by simpa using h)

/-- **Proposition 2.7 (i)**: the number of points in the annulus `C_{γ/n}` is at most `C n`. -/
theorem proposition2_7_i {γ : ℝ} (hγ : 0 < γ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ Λ : Set ℂ, Λ ⊆ ball 0 1 → UpperMZAt B n Λ →
      (Λ ∩ annulus γ n).Finite ∧ ((Λ ∩ annulus γ n).ncard : ℝ) ≤ C * n := by
  set B' := max B 0
  have hB0 : 0 ≤ B' := le_max_right _ _
  refine ⟨3 * Real.exp (4 * γ) * B' + 2 * B' + 1, by positivity, fun n hn Λ hΛ h ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hBB : B ≤ B' := le_max_left _ _
  refine finite_and_ncard_le (by positivity) ?_
  have hexp : 0 ≤ 3 * Real.exp (4 * γ) * B' * n := by positivity
  rcases lt_or_ge (2 * γ) n with hγn | _
  swap
  · refine (encard_le_ofReal_of_upperMZAt h inter_subset_left).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h1 : B * ((n : ℝ) + 1) ≤ B' * (2 * n) :=
      mul_le_mul hBB (by linarith) (by positivity) hB0
    linarith
  have hnorm : bergmanSq (fun z ↦ (X ^ n : ℂ[X]).eval z) = ENNReal.ofReal (1 / (n + 1)) := by
    rw [bergmanSq_eval, natDegree_X_pow, Finset.sum_eq_single n]
    · simp
    · intro j _ hj
      simp [coeff_X_pow, hj]
    · simp
  have hc : 0 < Real.exp (-(4 * γ)) / (3 * n ^ 2) := by
    have : (0 : ℝ) < n := by linarith
    positivity
  have hterm : ∀ a ∈ Λ ∩ annulus γ n, Real.exp (-(4 * γ)) / (3 * n ^ 2) ≤
      ‖(X ^ n : ℂ[X]).eval a‖ ^ 2 / ‖bergmanKernelN n a a‖ := by
    intro a ha
    have hK : 0 < ‖bergmanKernelN n a a‖ :=
      one_pos.trans_le (one_le_norm_bergmanKernelN_self n a)
    have ha1 : ‖a‖ ≤ 1 := (mem_ball_zero_iff.1 (hΛ ha.1)).le
    have hK3 : ‖bergmanKernelN n a a‖ ≤ 3 * n ^ 2 :=
      (norm_bergmanKernelN_self_le n ha1).trans (by nlinarith)
    have h0 : 0 ≤ 1 - γ / n := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have h1 : Real.exp (-(2 * γ)) ≤ ‖a‖ ^ n :=
      (exp_neg_two_mul_le_pow hγ.le hγn.le).trans (pow_le_pow_left₀ h0 ha.2.1 n)
    have h2 : Real.exp (-(4 * γ)) ≤ (‖a‖ ^ n) ^ 2 := by
      have h3 := pow_le_pow_left₀ (Real.exp_nonneg _) h1 2
      rwa [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * -(2 * γ) = -(4 * γ) by push_cast; ring]
        at h3
    rw [eval_pow, eval_X, norm_pow]
    exact div_le_div₀ (sq_nonneg _) h2 hK hK3
  refine (encard_le_of_forall_le h inter_subset_left (natDegree_X_pow_le n) hc (by positivity)
    hnorm hterm).trans (ENNReal.ofReal_le_ofReal ?_)
  have : (0 : ℝ) < n := by linarith
  have h1 : B * (1 / (n + 1)) / (Real.exp (-(4 * γ)) / (3 * n ^ 2)) =
      3 * Real.exp (4 * γ) * B * (n ^ 2 / (n + 1)) := by
    rw [Real.exp_neg]
    field_simp
  have h2 : (n : ℝ) ^ 2 / (n + 1) ≤ n := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h3 : 3 * Real.exp (4 * γ) * B * (n ^ 2 / (n + 1)) ≤ 3 * Real.exp (4 * γ) * B' * n :=
    mul_le_mul (mul_le_mul_of_nonneg_left hBB (by positivity)) h2 (by positivity)
      (by positivity)
  have h4 : 0 ≤ (2 * B' + 1) * n := by positivity
  rw [h1]
  linarith

/-- **Proposition 2.7 (ii)**, with `γ₀ = 3`: the number of points in the discs `B(z, (1 - |z|)/2)`
of the bulk is bounded. -/
theorem proposition2_7_ii (B : ℝ) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ Λ : Set ℂ, Λ ⊆ ball 0 1 → UpperMZAt B n Λ →
      ∀ z ∈ bulk 3 n, (Λ ∩ ball z ((1 - ‖z‖) / 2)).encard ≤ C := by
  refine ⟨⌈400 * B⌉₊, fun n hn Λ hΛ h z hz ↦ encard_le_ceil ?_⟩
  obtain ⟨p, hp, hpe⟩ := exists_polynomial_eq_normKernelN n z
  have hnorm : bergmanSq (fun x ↦ p.eval x) = ENNReal.ofReal 1 := by
    simp only [hpe, bergmanSq_normKernelN, ENNReal.ofReal_one]
  have hterm : ∀ a ∈ Λ ∩ ball z ((1 - ‖z‖) / 2), (1 / 400 : ℝ) ≤
      ‖p.eval a‖ ^ 2 / ‖bergmanKernelN n a a‖ := by
    intro a ha
    have hz1 : ‖z‖ < 1 := (show ‖z‖ < 1 - 3 / (n : ℝ) from hz).trans_le
      (sub_le_self _ (by positivity))
    have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 (hΛ ha.1)
    have haz : ‖a - z‖ < (1 - ‖z‖) / 2 := by
      simpa only [mem_ball, dist_eq_norm] using ha.2
    have hsq : 1 - ‖z‖ ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h1 := (lemma2_3_i_three hn hz (z := a) (ball_subset_ball (by linarith) ha.2)).1
    have : 0 < 1 - ‖z‖ := by linarith
    have h2 : 1 / (10 * (1 - ‖z‖)) ≤ ‖p.eval a‖ := by
      rw [hpe]
      refine le_trans (one_div_le_one_div_of_le (by nlinarith [norm_nonneg z]) ?_) h1
      nlinarith [norm_nonneg z]
    have h3 : (1 - ‖z‖) / 2 ≤ 1 - ‖a‖ ^ 2 := by
      have h4 := norm_le_norm_add_norm_sub' a z
      nlinarith [norm_nonneg a]
    have hK : 0 < ‖bergmanKernelN n a a‖ :=
      one_pos.trans_le (one_le_norm_bergmanKernelN_self n a)
    have hK4 : ‖bergmanKernelN n a a‖ ≤ 4 / (1 - ‖z‖) ^ 2 := by
      refine (norm_bergmanKernelN_self_le_bergmanKernel n ha1).trans ?_
      rw [norm_bergmanKernel_self]
      have h5 := pow_le_pow_left₀ (by linarith) h3 2
      refine (one_div_le_one_div_of_le (by positivity) h5).trans_eq ?_
      field_simp
      ring
    have h6 := pow_le_pow_left₀ (by positivity) h2 2
    refine le_trans (le_of_eq ?_) (div_le_div₀ (sq_nonneg _) h6 hK hK4)
    field_simp
    ring
  refine (encard_le_of_forall_le h inter_subset_left hp (by norm_num) zero_le_one hnorm
    hterm).trans_eq ?_
  congr 1
  ring

/-- **Proposition 2.7 (ii)**, consequence: the points in the bulk are a disjoint union of a bounded
number of separated sets, with a separation independent of `n`. -/
theorem proposition2_7_ii_partition (B : ℝ) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ Λ : Set ℂ, Λ ⊆ ball 0 1 → UpperMZAt B n Λ →
      ∃ Λs : Fin C → Set ℂ, (∀ i, IsDeltaSeparated (1 / 5) (Λs i)) ∧ Λ ∩ bulk 3 n = ⋃ i, Λs i ∧
        Pairwise fun i j ↦ Disjoint (Λs i) (Λs j) := by
  obtain ⟨C, hC⟩ := proposition2_7_ii B
  refine ⟨C, fun n hn Λ hΛ h ↦ ?_⟩
  refine exists_separated_partition (inter_subset_left.trans hΛ) fun w hw ↦ ?_
  exact (encard_le_encard (inter_subset_inter_left _ inter_subset_left)).trans
    (hC n hn Λ hΛ h w hw.2)

/-- **Proposition 2.7 (iii)**: the number of points in the discs of radius `ε / n` near the boundary
is bounded. -/
theorem proposition2_7_iii {γ : ℝ} (hγ : 0 < γ) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ Λ : Set ℂ, Λ ⊆ ball 0 1 → UpperMZAt B n Λ →
      ∀ z ∈ annulus γ n, (Λ ∩ ball z (ε / n)).encard ≤ C := by
  obtain ⟨K, ε, hK, hε, hlem⟩ := lemma2_3_ii hγ
  refine ⟨ε, hε, ⌈max (3 * K ^ 2 * B) (B * (γ + 1))⌉₊, fun n hn Λ hΛ h z hz ↦ encard_le_ceil ?_⟩
  rcases lt_or_ge γ n with hγn | hγn
  swap
  · refine (encard_le_ofReal_of_upperMZAt h inter_subset_left).trans ?_
    rcases le_total B 0 with hB | hB
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hB (by positivity))]
      exact zero_le
    · exact ENNReal.ofReal_le_ofReal
        (le_max_of_le_right (mul_le_mul_of_nonneg_left (by linarith) hB))
  obtain ⟨p, hp, hpe⟩ := exists_polynomial_eq_normKernelN n z
  have hnorm : bergmanSq (fun x ↦ p.eval x) = ENNReal.ofReal 1 := by
    simp only [hpe, bergmanSq_normKernelN, ENNReal.ofReal_one]
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ a ∈ Λ ∩ ball z (ε / n), 1 / (3 * K ^ 2) ≤
      ‖p.eval a‖ ^ 2 / ‖bergmanKernelN n a a‖ := by
    intro a ha
    have hKa : 0 < ‖bergmanKernelN n a a‖ :=
      one_pos.trans_le (one_le_norm_bergmanKernelN_self n a)
    have ha1 : ‖a‖ ≤ 1 := (mem_ball_zero_iff.1 (hΛ ha.1)).le
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hK3 : ‖bergmanKernelN n a a‖ ≤ 3 * n ^ 2 :=
      (norm_bergmanKernelN_self_le n ha1).trans (by nlinarith)
    have h1 : (n : ℝ) / K ≤ ‖p.eval a‖ := by
      rw [hpe]; exact (hlem n hγn z hz a ha.2).1
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    refine le_trans (le_of_eq ?_) (div_le_div₀ (sq_nonneg _) h2 hKa hK3)
    field_simp
  refine (encard_le_of_forall_le h inter_subset_left hp (by positivity) zero_le_one hnorm
    hterm).trans (ENNReal.ofReal_le_ofReal (le_max_of_le_left (le_of_eq ?_)))
  field_simp

/-- **Corollary 2.8**: a set with the upper inequality has at most `C n` points. -/
theorem corollary2_8 (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ Λ : Set ℂ, Λ ⊆ ball 0 1 → UpperMZAt B n Λ →
      Λ.Finite ∧ (Λ.ncard : ℝ) ≤ C * n := by
  obtain ⟨C₁, hC₁, h1⟩ := proposition2_7_i (γ := 3) (by norm_num) B
  obtain ⟨C, h2⟩ := proposition2_7_ii B
  refine ⟨C₁ + 66 * C, by positivity, fun n hn Λ hΛ h ↦ ?_⟩
  obtain ⟨hfin, hcard⟩ := h1 n hn Λ hΛ h
  obtain ⟨Γ, hΓ, hsep, hcov⟩ := AnalysisToolkit.exists_subset_separated_cover (Γ := bulk 3 n)
    (d := pseudoDist)
    (fun a _ b _ ↦ by rw [pseudoDist_eq, pseudoDist_eq, TauCeti.pseudoHyperbolicExpr_comm])
    (fun a _ ↦ by simp [pseudoDist]) (δ := 1 / 5) (by norm_num)
  have hsub : Λ ∩ bulk 3 n ⊆ ⋃ y ∈ Γ, Λ ∩ ball y ((1 - ‖y‖) / 2) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hcov x hx.2
    have hlt : ∀ w ∈ bulk 3 n, ‖w‖ < 1 := fun w hw ↦
      (show ‖w‖ < 1 - 3 / (n : ℝ) from hw).trans_le (sub_le_self _ (by positivity))
    have hy1 := hlt y (hΓ hy)
    have hx' : x ∈ hypDisc y (1 / 5) := ⟨hlt x hx.2, hxy⟩
    have h3 := hypDisc_subset_ball hy1 (ρ := 1 / 5) (by norm_num) hx'
    refine mem_biUnion hy ⟨hx.1, ball_subset_ball ?_ h3⟩
    nlinarith [mul_nonneg (sub_nonneg.2 hy1.le) (sub_nonneg.2 hy1.le), norm_nonneg y]
  have hbulk : (Λ ∩ bulk 3 n).encard ≤ (66 * n * C : ℕ) :=
    encard_le_of_subset_biUnion (encard_separated_bulk_le hn hΓ hsep)
      (fun y hy ↦ h2 n hn Λ hΛ h y (hΓ hy)) hsub
  have hbfin : (Λ ∩ bulk 3 n).Finite := finite_of_encard_le_coe hbulk
  have hbcard : (Λ ∩ bulk 3 n).ncard ≤ 66 * n * C := by
    rw [← hbfin.cast_ncard_eq] at hbulk
    exact_mod_cast hbulk
  have hunion : Λ = Λ ∩ annulus 3 n ∪ Λ ∩ bulk 3 n := by
    refine Subset.antisymm (fun x hx ↦ ?_) (union_subset inter_subset_left inter_subset_left)
    rcases lt_or_ge ‖x‖ (1 - 3 / (n : ℝ)) with hx' | hx'
    · exact Or.inr ⟨hx, hx'⟩
    · exact Or.inl ⟨hx, hx', mem_ball_zero_iff.1 (hΛ hx)⟩
  have h4 : Λ.ncard ≤ (Λ ∩ annulus 3 n).ncard + 66 * n * C := by
    conv_lhs => rw [hunion]
    exact (ncard_union_le _ _).trans (Nat.add_le_add_left hbcard _)
  refine ⟨(hfin.union hbfin).subset hunion.subset, ?_⟩
  have h5 : (Λ.ncard : ℝ) ≤ (Λ ∩ annulus 3 n).ncard + 66 * n * C := by exact_mod_cast h4
  linarith

/-- **Theorem 2.9**, (i) ⇒ (ii), for every `γ ≥ 3`, with uniform constants. -/
theorem theorem2_9_necessity {γ : ℝ} (hγ : 3 ≤ γ) (B : ℝ) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ Λ : Set ℂ, Λ ⊆ ball 0 1 → UpperMZAt B n Λ →
      (∀ w ∈ bulk γ n, (Λ ∩ ball w ((1 - ‖w‖) / 2)).encard ≤ C) ∧
        ∀ w ∈ annulus γ n, (Λ ∩ ball w (1 / n)).encard ≤ C := by
  obtain ⟨C₁, h1⟩ := proposition2_7_ii B
  obtain ⟨ε, hε, C₂, h2⟩ := proposition2_7_iii (γ := γ + 1) (by linarith) B
  set M := ⌊(2 / ε + 1) ^ 2⌋₊ with hM
  refine ⟨max C₁ (M * C₂), fun n hn Λ hΛ h ↦ ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩⟩
  · have hw3 : w ∈ bulk 3 n :=
      (show ‖w‖ < 1 - γ / (n : ℝ) from hw).trans_le (by gcongr)
    exact (h1 n hn Λ hΛ h w hw3).trans (by exact_mod_cast le_max_left _ _)
  have : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨S, hST, hScard, hcov⟩ := exists_net (T := Λ ∩ ball w (1 / n)) (δ := ε / n)
    (by positivity) inter_subset_right
  have hM' : ⌊(2 * (1 / (n : ℝ)) / (ε / n) + 1) ^ 2⌋₊ = M := by
    rw [hM]; congr 3; field_simp
  rw [hM'] at hScard
  have hsub : Λ ∩ ball w (1 / n) ⊆ ⋃ s ∈ S, Λ ∩ ball s (ε / n) := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (hcov hx)
    exact mem_biUnion hs ⟨hx.1, hxs⟩
  refine (encard_le_of_subset_biUnion hScard (fun s hs ↦ h2 n hn Λ hΛ h s ?_) hsub).trans
    (by exact_mod_cast le_max_right _ _)
  refine ⟨?_, mem_ball_zero_iff.1 (hΛ (hST hs).1)⟩
  have h3 : ‖s - w‖ < 1 / n := by simpa only [mem_ball, dist_eq_norm] using (hST hs).2
  have h4 := norm_le_norm_add_norm_sub s w
  have h5 : (γ + 1) / n = γ / n + 1 / n := add_div _ _ _
  have h6 : 1 - γ / n ≤ ‖w‖ := hw.1
  linarith

/-- The bulk part of Theorem 2.9, (ii) ⇒ (i). -/
private theorem sampleSum_bulk_le {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) {Λ : Set ℂ}
    (hΛ : Λ ⊆ ball 0 1) {C : ℕ}
    (h20 : ∀ w ∈ bulk γ n, (Λ ∩ ball w ((1 - ‖w‖) / 2)).encard ≤ C) (p : ℂ[X]) :
    sampleSum (bergmanKernelN n) (Λ ∩ bulk γ n) (fun z ↦ p.eval z) ≤
      ENNReal.ofReal ((1 - Real.exp (-(2 * γ)) * (1 + 2 * γ))⁻¹ * (100 * C)) *
        bergmanSq fun z ↦ p.eval z := by
  have hc := kernelConst_pos hγ
  have hΛb : Λ ∩ bulk γ n ⊆ ball 0 1 := inter_subset_left.trans hΛ
  obtain ⟨Λs, hsep, hU, -⟩ := exists_separated_partition hΛb (C := C) fun w hw ↦
    (encard_le_encard (inter_subset_inter_left _ inter_subset_left)).trans (h20 w hw.2)
  have hker : ∀ a ∈ Λ ∩ bulk γ n, (1 - Real.exp (-(2 * γ)) * (1 + 2 * γ)) *
      ‖bergmanKernel a a‖ ≤ ‖bergmanKernelN n a a‖ := fun a ha ↦
    (lemma2_2_i hγ hn (show ‖a‖ < 1 - γ / (n : ℝ) from ha.2).le).1
  have hbessel := sampleSum_iUnion_le_bergmanSq (δ := 1 / 5) (by norm_num) (by norm_num)
    (fun i ↦ ((subset_iUnion Λs i).trans hU.ge).trans hΛb) hsep
    (f := fun z ↦ p.eval z) p.differentiable.differentiableOn
  rw [← hU, show (4 * (C : ℝ) / (1 / 5) ^ 2) = 100 * C by ring] at hbessel
  refine (sampleSum_le_mul_of_kernel_le hc hker).trans ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hc.le), mul_assoc]
  gcongr

/-- The kernel of `𝒫ₙ` is at least `c n²` in the annulus `C_{γ/n}`, for all `n`. -/
private theorem min_mul_sq_le_norm_bergmanKernelN {γ : ℝ} (hγ : 0 < γ) {n : ℕ} {z : ℂ}
    (hz : z ∈ annulus γ n) :
    min (Real.exp (-(4 * γ)) / 4) (1 / γ ^ 2) * n ^ 2 ≤ ‖bergmanKernelN n z z‖ := by
  rcases lt_or_ge γ n with h | h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (lemma2_2_ii_lower hγ h hz)
  · refine le_trans ?_ (one_le_norm_bergmanKernelN_self n z)
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans ?_
    rw [one_div_mul_eq_div, div_le_one (by positivity)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg n) h 2

/-- The set `Λ ∩ C_{γ/n}` is finite if (21) holds. -/
private theorem finite_inter_annulus {γ : ℝ} {n : ℕ} (hn : 1 ≤ n) {Λ : Set ℂ} {C : ℕ}
    (h21 : ∀ w ∈ annulus γ n, (Λ ∩ ball w (1 / n)).encard ≤ C) :
    (Λ ∩ annulus γ n).Finite := by
  have htb : TotallyBounded (annulus γ n) :=
    (isCompact_closedBall (0 : ℂ) 1).totallyBounded.subset fun z hz ↦
      mem_closedBall_zero_iff.2 hz.2.le
  have : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨t, ht, htfin, hcov⟩ := finite_approx_of_totallyBounded htb (1 / n) (by positivity)
  refine (htfin.biUnion fun y hy ↦ finite_of_encard_le_coe (h21 y (ht hy))).subset fun x hx ↦ ?_
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx.2)
  exact mem_biUnion hy ⟨hx.1, hxy⟩

/-- Bounded overlap: a point is in at most `25 C` of the discs `B(λ, 1/n)`, `λ ∈ Λ ∩ C_{γ/n}`. -/
private theorem encard_overlap_le {γ : ℝ} {n : ℕ} (hn : 1 ≤ n) {Λ : Set ℂ} {C : ℕ}
    (h21 : ∀ w ∈ annulus γ n, (Λ ∩ ball w (1 / n)).encard ≤ C) (z : ℂ) :
    {a ∈ Λ ∩ annulus γ n | z ∈ ball a (1 / n)}.encard ≤ (25 * C : ℕ) := by
  set T := {a ∈ Λ ∩ annulus γ n | z ∈ ball a (1 / n)}
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rcases T.eq_empty_or_nonempty with h0 | ⟨a₀, ha₀⟩
  · simp [h0]
  have hT : T ⊆ ball a₀ (2 / n) := by
    intro a ha
    have h1 : dist a z < 1 / n := by rw [dist_comm]; exact ha.2
    have h2 : dist z a₀ < 1 / n := ha₀.2
    have h3 : 2 / (n : ℝ) = 1 / n + 1 / n := by ring
    rw [mem_ball, h3]
    exact (dist_triangle a z a₀).trans_lt (add_lt_add h1 h2)
  obtain ⟨S, hST, hScard, hcov⟩ := exists_net (δ := 1 / n) (by positivity) hT
  have hM : ⌊(2 * (2 / (n : ℝ)) / (1 / n) + 1) ^ 2⌋₊ = 25 := by
    have : 2 * (2 / (n : ℝ)) / (1 / n) = 4 := by field_simp; ring
    rw [this]
    norm_num
  rw [hM] at hScard
  refine encard_le_of_subset_biUnion (F := fun s ↦ Λ ∩ ball s (1 / n)) hScard
    (fun s hs ↦ h21 s (hST hs).1.2) fun x hx ↦ ?_
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (hcov hx)
  exact mem_biUnion hs ⟨hx.1.1, hxs⟩

/-- The sum of the integrals over the discs `B(λ, 1/n)`, `λ ∈ Λ ∩ C_{γ/n}`. -/
private theorem sum_setLIntegral_ball_le {γ : ℝ} {n : ℕ} (hn : 1 ≤ n) {Λ : Set ℂ} {C : ℕ}
    (h21 : ∀ w ∈ annulus γ n, (Λ ∩ ball w (1 / n)).encard ≤ C) {s : Finset ℂ}
    (hs : (s : Set ℂ) = Λ ∩ annulus γ n) {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∑ a ∈ s, ∫⁻ z in ball a (1 / n), F z ≤
      (25 * C : ℕ) * ∫⁻ z in ball (0 : ℂ) (1 + 1 / n), F z := by
  have h1 : ∀ a ∈ s, ∫⁻ z in ball a (1 / n), F z =
      ∫⁻ z in ball (0 : ℂ) (1 + 1 / n), (ball a (1 / n)).indicator F z := by
    intro a ha
    have ha' : a ∈ Λ ∩ annulus γ n := hs ▸ ha
    have hsub : ball a (1 / n) ⊆ ball (0 : ℂ) (1 + 1 / n) := by
      refine ball_subset_ball' ?_
      rw [dist_zero_right]
      linarith [ha'.2.2]
    rw [setLIntegral_indicator measurableSet_ball, inter_eq_left.2 hsub]
  rw [Finset.sum_congr rfl h1, ← lintegral_finsetSum _ fun a _ ↦ hF.indicator measurableSet_ball,
    ← lintegral_const_mul _ hF]
  refine lintegral_mono fun z ↦ ?_
  classical
  have h2 : ∑ a ∈ s, (ball a (1 / n)).indicator F z =
      (s.filter fun a ↦ z ∈ ball a (1 / n)).card * F z := by
    simp only [indicator_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h3 : (s.filter fun a ↦ z ∈ ball a (1 / n)).card ≤ 25 * C := by
    have h4 := encard_overlap_le hn h21 z
    rw [← hs] at h4
    have h5 : {a ∈ (s : Set ℂ) | z ∈ ball a (1 / n)} =
        ((s.filter fun a ↦ z ∈ ball a (1 / n) : Finset ℂ) : Set ℂ) := by
      rw [Finset.coe_filter]; rfl
    rw [h5, encard_coe_eq_coe_finsetCard] at h4
    exact_mod_cast h4
  rw [h2]
  gcongr

/-- The annulus part of Theorem 2.9, (ii) ⇒ (i). -/
private theorem sampleSum_annulus_le {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) {Λ : Set ℂ}
    {C : ℕ} (h21 : ∀ w ∈ annulus γ n, (Λ ∩ ball w (1 / n)).encard ≤ C) {p : ℂ[X]}
    (hp : p.natDegree ≤ n) :
    sampleSum (bergmanKernelN n) (Λ ∩ annulus γ n) (fun z ↦ p.eval z) ≤
      ENNReal.ofReal (25 * C * Real.exp 4 / min (Real.exp (-(4 * γ)) / 4) (1 / γ ^ 2)) *
        bergmanSq fun z ↦ p.eval z := by
  set c : ℝ := min (Real.exp (-(4 * γ)) / 4) (1 / γ ^ 2) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hfin := finite_inter_annulus hn h21
  set s := hfin.toFinset
  have hs : (s : Set ℂ) = Λ ∩ annulus γ n := hfin.coe_toFinset
  set F : ℂ → ℝ≥0∞ := fun z ↦ ‖p.eval z‖ₑ ^ 2
  have hF : Measurable F := by fun_prop
  have hterm : ∀ a ∈ s, ‖p.eval a‖ₑ ^ 2 / ‖bergmanKernelN n a a‖ₑ ≤
      ENNReal.ofReal (1 / (Real.pi * c)) * ∫⁻ z in ball a (1 / n), F z := by
    intro a ha
    have ha' : a ∈ Λ ∩ annulus γ n := hfin.mem_toFinset.1 ha
    have hK : 0 < ‖bergmanKernelN n a a‖ :=
      one_pos.trans_le (one_le_norm_bergmanKernelN_self n a)
    have hKc := min_mul_sq_le_norm_bergmanKernelN hγ ha'.2
    have hsub := AnalysisToolkit.ofReal_pi_mul_sq_mul_norm_sq_le_setLIntegral_ball
      (a := a) (r := 1 / n) (g := fun z ↦ p.eval z) (by positivity)
      p.differentiable.differentiableOn
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hsub
    refine le_trans ?_ (mul_le_mul_right hsub _)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_div_of_pos hK, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hKc).trans_eq ?_
    rw [← hc]
    field_simp
  have hsum : sampleSum (bergmanKernelN n) (Λ ∩ annulus γ n) (fun z ↦ p.eval z) =
      ∑ a ∈ s, ‖p.eval a‖ₑ ^ 2 / ‖bergmanKernelN n a a‖ₑ := by
    rw [← hs]
    exact Finset.tsum_subtype s fun a ↦ ‖p.eval a‖ₑ ^ 2 / ‖bergmanKernelN n a a‖ₑ
  have hint : ∫⁻ z in ball (0 : ℂ) (1 + 1 / n), F z ≤
      ENNReal.ofReal (Real.pi * Real.exp 4) * bergmanSq fun z ↦ p.eval z := by
    have h1 := setLIntegral_ball_le_pow_mul_bergmanSq hp (ρ := 1 + 1 / n)
      (le_add_of_nonneg_right (by positivity))
    rw [ENNReal.inv_mul_le_iff (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul Real.pi_pos.le] at h1
    refine h1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    have h2 : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / n) := by
      rw [add_comm]; exact Real.add_one_le_exp _
    refine (pow_le_pow_left₀ (by positivity) h2 _).trans ?_
    rw [← Real.exp_natCast_mul, Real.exp_le_exp, mul_one_div, div_le_iff₀ hn0]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith
  rw [hsum]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_right ((sum_setLIntegral_ball_le hn h21 hs hF).trans
    (mul_le_mul_right hint _)) _).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast (25 * C),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  push_cast
  field_simp

/-- **Theorem 2.9**, (ii) ⇒ (i), for every `γ > 0`, with uniform constants. -/
theorem theorem2_9_sufficiency {γ : ℝ} (hγ : 0 < γ) (C : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ Λ : Set ℂ, Λ ⊆ ball 0 1 →
      (∀ w ∈ bulk γ n, (Λ ∩ ball w ((1 - ‖w‖) / 2)).encard ≤ C) →
      (∀ w ∈ annulus γ n, (Λ ∩ ball w (1 / n)).encard ≤ C) → UpperMZAt B n Λ := by
  set c₁ : ℝ := 1 - Real.exp (-(2 * γ)) * (1 + 2 * γ)
  have hc₁0 : 0 < c₁ := kernelConst_pos hγ
  set c₂ : ℝ := min (Real.exp (-(4 * γ)) / 4) (1 / γ ^ 2)
  have : 0 < c₂ := lt_min (by positivity) (by positivity)
  set B₁ : ℝ := c₁⁻¹ * (100 * C)
  set B₂ : ℝ := 25 * C * Real.exp 4 / c₂
  have hB₁0 : 0 ≤ B₁ := by positivity
  have hB₂0 : 0 ≤ B₂ := by positivity
  refine ⟨B₁ + B₂ + 1, by positivity, fun n hn Λ hΛ h20 h21 p hp ↦ ?_⟩
  have hbulk := sampleSum_bulk_le hγ hn hΛ h20 p
  have hann := sampleSum_annulus_le hγ hn h21 hp
  have hunion : Λ = Λ ∩ bulk γ n ∪ Λ ∩ annulus γ n := by
    refine Subset.antisymm (fun x hx ↦ ?_) (union_subset inter_subset_left inter_subset_left)
    rcases lt_or_ge ‖x‖ (1 - γ / (n : ℝ)) with hx' | hx'
    · exact Or.inl ⟨hx, hx'⟩
    · exact Or.inr ⟨hx, hx', mem_ball_zero_iff.1 (hΛ hx)⟩
  have hsplit : sampleSum (bergmanKernelN n) Λ (fun z ↦ p.eval z) ≤
      sampleSum (bergmanKernelN n) (Λ ∩ bulk γ n) (fun z ↦ p.eval z) +
        sampleSum (bergmanKernelN n) (Λ ∩ annulus γ n) (fun z ↦ p.eval z) :=
    (sampleSum_mono hunion.subset).trans sampleSum_union_le
  refine (hsplit.trans (add_le_add hbulk hann)).trans ?_
  rw [← add_mul, ← ENNReal.ofReal_add hB₁0 hB₂0]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)) _

/-- **Theorem 2.9**: geometric description of the families with the upper Marcinkiewicz–Zygmund
inequality in the Bergman space, (20) and (21). -/
theorem theorem2_9 {Λ : ℕ → Set ℂ} (hΛ : ∀ n, Λ n ⊆ ball 0 1) :
    (∃ B : ℝ, 0 < B ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, UpperMZAt B n (Λ n)) ↔
      ∃ γ : ℝ, 0 < γ ∧ ∃ C n₀ : ℕ, ∀ n ≥ n₀,
        (∀ w ∈ bulk γ n, (Λ n ∩ ball w ((1 - ‖w‖) / 2)).encard ≤ C) ∧
          ∀ w ∈ annulus γ n, (Λ n ∩ ball w (1 / n)).encard ≤ C := by
  constructor
  · rintro ⟨B, -, n₀, h⟩
    obtain ⟨C, hC⟩ := theorem2_9_necessity (γ := 3) le_rfl B
    refine ⟨3, by norm_num, C, max n₀ 1, fun n hn ↦ ?_⟩
    exact hC n ((le_max_right _ _).trans hn) (Λ n) (hΛ n) (h n ((le_max_left _ _).trans hn))
  · rintro ⟨γ, hγ, C, n₀, h⟩
    obtain ⟨B, hB, hsuff⟩ := theorem2_9_sufficiency hγ C
    refine ⟨B, hB, max n₀ 1, fun n hn ↦ ?_⟩
    have h' := h n ((le_max_left _ _).trans hn)
    exact hsuff n ((le_max_right _ _).trans hn) (Λ n) (hΛ n) h'.1 h'.2

/-- Any `n + 1` points give a sampling inequality for `𝒫ₙ`, with constants that depend on the points
(introduction of the paper). -/
theorem exists_sampling_of_card_lt {n : ℕ} {s : Finset ℂ} (hs : n < s.card) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ p : ℂ[X], p.natDegree ≤ n →
      ENNReal.ofReal A * bergmanSq (fun z ↦ p.eval z) ≤
          sampleSum (bergmanKernelN n) s (fun z ↦ p.eval z) ∧
        sampleSum (bergmanKernelN n) s (fun z ↦ p.eval z) ≤
          ENNReal.ofReal B * bergmanSq fun z ↦ p.eval z := by
  set L : (Fin (n + 1) → ℂ) →ₗ[ℂ] (s → ℂ) :=
    LinearMap.pi fun a ↦ ∑ i : Fin (n + 1), ((a : ℂ) ^ (i : ℕ)) • LinearMap.proj i with hL
  have hLapp : ∀ (c : Fin (n + 1) → ℂ) (a : s),
      L c a = ∑ i : Fin (n + 1), (a : ℂ) ^ (i : ℕ) * c i := by
    intro c a
    simp [hL]
  have hcoeff : ∀ p : ℂ[X], p.natDegree ≤ n → ∀ a : s,
      L (fun i ↦ p.coeff i) a = p.eval (a : ℂ) := by
    intro p hp a
    rw [hLapp, eval_eq_sum_range' (Nat.lt_succ_of_le hp), ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hker : LinearMap.ker L = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun c hc ↦ ?_
    set q : ℂ[X] := ∑ i : Fin (n + 1), Polynomial.C (c i) * X ^ (i : ℕ) with hq
    have hqdeg : q.natDegree ≤ n := natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 i.isLt)
    have hq0 : q = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q s (fun a ha ↦ ?_)
        (hqdeg.trans_lt hs)
      have h1 := congrFun hc ⟨a, ha⟩
      rw [hLapp, Pi.zero_apply] at h1
      rw [hq, eval_finsetSum, ← h1]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [eval_C_mul, eval_pow, eval_X, mul_comm]
    funext i
    have h2 : q.coeff i = c i := by
      simp only [hq, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    rw [← h2, hq0, coeff_zero, Pi.zero_apply]
  obtain ⟨K, -, hK⟩ := L.exists_antilipschitzWith hker
  set M : ℝ := ∑ a ∈ s, ‖bergmanKernelN n a a‖
  set D : ℝ := (n + 1) * (K : ℝ) ^ 2 * M + 1 with hD
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hD0 : 0 < D := by positivity
  have hKpos : ∀ a : ℂ, 0 < ‖bergmanKernelN n a a‖ := fun a ↦
    one_pos.trans_le (one_le_norm_bergmanKernelN_self n a)
  have hs0 : (0 : ℝ) < s.card := by exact_mod_cast (Nat.zero_le n).trans_lt hs
  refine ⟨D⁻¹, s.card, inv_pos.2 hD0, hs0, fun p hp ↦ ⟨?_, ?_⟩⟩
  swap
  · have hterm : ∀ a : (s : Set ℂ), ‖p.eval (a : ℂ)‖ₑ ^ 2 / ‖bergmanKernelN n a a‖ₑ ≤
        bergmanSq fun z ↦ p.eval z := fun a ↦ ENNReal.div_le_of_le_mul' (enorm_eval_sq_le hp _)
    unfold sampleSum
    refine (Summable.tsum_le_tsum hterm CompleteLattice.summable
      CompleteLattice.summable).trans_eq ?_
    rw [ENNReal.tsum_set_const, encard_coe_eq_coe_finsetCard, ENNReal.ofReal_natCast,
      ENat.toENNReal_coe]
  set c : Fin (n + 1) → ℂ := fun i ↦ p.coeff i
  set S : ℝ := ∑ a ∈ s, ‖p.eval a‖ ^ 2 / ‖bergmanKernelN n a a‖
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ ↦ by positivity
  have hLc : ‖L c‖ ^ 2 ≤ M * S := by
    have h1 : ‖L c‖ ≤ √(M * S) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a ↦ ?_
      refine Real.le_sqrt_of_sq_le ?_
      rw [hcoeff p hp a]
      have h2 : ‖p.eval (a : ℂ)‖ ^ 2 / ‖bergmanKernelN n a a‖ ≤ S :=
        Finset.single_le_sum (f := fun a ↦ ‖p.eval a‖ ^ 2 / ‖bergmanKernelN n a a‖)
          (fun a _ ↦ by positivity) a.property
      have h3 : ‖bergmanKernelN n a a‖ ≤ M :=
        Finset.single_le_sum (f := fun a ↦ ‖bergmanKernelN n a a‖) (fun a _ ↦ norm_nonneg _)
          a.property
      rw [div_le_iff₀ (hKpos _), mul_comm] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right h3 hS0)
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
    rw [Real.sq_sqrt (mul_nonneg hM0 hS0)]
  have hcK : ‖c‖ ≤ K * ‖L c‖ := by
    simpa only [dist_zero_right, map_zero] using hK.le_mul_dist c 0
  have hnorm : ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ ^ 2 / (k + 1) ≤ D * S := by
    have h1 : ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ ^ 2 / (k + 1) ≤
        ∑ _k ∈ Finset.range (n + 1), ‖c‖ ^ 2 := by
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ hp)) fun _ _ _ ↦ sq_nonneg _)
      have hk' : k < n + 1 := (Finset.mem_range.1 hk).trans_le (Nat.succ_le_succ hp)
      refine (div_le_self (sq_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg k))).trans ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm c ⟨k, hk'⟩) 2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add_one] at h1
    have h2 : ‖c‖ ^ 2 ≤ (K : ℝ) ^ 2 * (M * S) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hcK 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hLc (sq_nonneg _)
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_)
    rw [hD]
    nlinarith
  rw [sampleSum_coe_finset s (fun a _ ↦ norm_pos_iff.1 (hKpos a)), bergmanSq_eval,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hD0.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rwa [inv_mul_le_iff₀ hD0]

end MZPolynomials
