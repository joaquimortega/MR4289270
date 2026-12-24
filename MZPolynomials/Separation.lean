/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.LocalEstimates
public import AnalysisToolkit.Disc.PseudoHyperbolic
public import AnalysisToolkit.Sequences.Separated
public import MZPolynomials.BergmanKernels
public import MZPolynomials.SampleSum

/-!
# Separation and Carleson-type conditions

Section 2.3 of the paper, first part: the pseudohyperbolic distance and separated sets, Lemma 2.6,
and the characterization of the sets with the upper sampling inequality, Proposition 2.4.

The file also has the facts that the other files of Section 2 share: symmetry of the distance,
positivity of the kernel on the diagonal, the submean value inequality for `‖g‖ₑ²`, the covering of
a bounded set of the plane by a bounded number of small discs, and the estimate
`∫_{B(0, 1 + 1/n)} |p|² ≤ e⁴ ∫_𝔻 |p|²` for `p ∈ 𝒫ₙ`.

## Implementation notes

* `exists_separated_partition`: the greedy colouring is done class by class. A maximal subfamily
  with disjoint discs is removed (Zorn), which lowers the bound `C` by one; no enumeration of `Λ`
  is needed.
* Lemma 2.6 integrates over the disjoint union of the discs with `lintegral_biUnion`, which needs
  no measurability of `f` outside the unit disc.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-! ### The bulk and the annulus -/

/-- A set of the unit disc is the union of its parts in the bulk and in the annulus. -/
theorem inter_bulk_union_inter_annulus (γ : ℝ) (n : ℕ) {Λ : Set ℂ} (hΛ : Λ ⊆ ball 0 1) :
    Λ ∩ bulk γ n ∪ Λ ∩ annulus γ n = Λ := by
  refine Subset.antisymm (union_subset inter_subset_left inter_subset_left) fun x hx ↦ ?_
  rcases lt_or_ge ‖x‖ (1 - γ / (n : ℝ)) with hx' | hx'
  · exact Or.inl ⟨hx, hx'⟩
  · exact Or.inr ⟨hx, hx', mem_ball_zero_iff.1 (hΛ hx)⟩

/-! ### The pseudohyperbolic distance -/

/-- `pseudoDist` is the pseudohyperbolic expression of Tau Ceti. -/
theorem pseudoDist_eq (z w : ℂ) : pseudoDist z w = TauCeti.pseudoHyperbolicExpr z w := by
  rw [pseudoDist, TauCeti.pseudoHyperbolicExpr_def, mul_comm]

/-- The pseudohyperbolic distance is symmetric. -/
theorem pseudoDist_comm (z w : ℂ) : pseudoDist z w = pseudoDist w z := by
  rw [pseudoDist_eq, pseudoDist_eq, TauCeti.pseudoHyperbolicExpr_comm]

/-- The first inclusion of (16): `B(w, ρ (1 - |w|²)/(1 + ρ)) ⊆ Δ(w, ρ)`. -/
theorem ball_subset_hypDisc {w : ℂ} (hw : ‖w‖ < 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ball w (ρ / (1 + ρ) * (1 - ‖w‖ ^ 2)) ⊆ hypDisc w ρ := by
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  have hw0 := norm_nonneg w
  have hA : 0 < 1 - ‖w‖ ^ 2 := by nlinarith
  have hzw : ‖z - w‖ * (1 + ρ) < ρ * (1 - ‖w‖ ^ 2) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)] at hz
    exact hz
  have hz1 : ‖z‖ < 1 := by
    have h1 : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := norm_le_norm_add_norm_sub' z w
    have h2 : ‖z - w‖ < (1 - ‖w‖ ^ 2) / 2 := by nlinarith [norm_nonneg (z - w)]
    nlinarith [sq_nonneg (1 - ‖w‖)]
  have hden : 1 - ‖w‖ ^ 2 - ‖z - w‖ ≤ ‖1 - z * conj w‖ := by
    have e : 1 - z * conj w = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) - conj w * (z - w) := by
      push_cast
      rw [← Complex.mul_conj']
      ring
    have h1 := norm_sub_norm_le (((1 - ‖w‖ ^ 2 : ℝ)) : ℂ) (conj w * (z - w))
    rw [← e, Complex.norm_real, Real.norm_of_nonneg hA.le, norm_mul, Complex.norm_conj] at h1
    nlinarith [norm_nonneg (z - w)]
  have hlt : ‖z - w‖ < ρ * ‖1 - z * conj w‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hden hρ.le]
  have hpos : 0 < ‖1 - z * conj w‖ := by
    refine lt_of_not_ge fun hc ↦ ?_
    nlinarith [norm_nonneg (z - w), mul_le_mul_of_nonneg_left hc hρ.le]
  refine ⟨hz1, ?_⟩
  rw [pseudoDist, norm_div, div_lt_iff₀ hpos]
  exact hlt

/-- The second inclusion of (16): `Δ(w, ρ) ⊆ B(w, ρ (1 - |w|²)/(1 - ρ))`. It holds for all `ρ < 1`,
not only for `ρ < 1/2`. -/
theorem hypDisc_subset_ball {w : ℂ} (hw : ‖w‖ < 1) {ρ : ℝ} (hρ1 : ρ < 1) :
    hypDisc w ρ ⊆ ball w (ρ / (1 - ρ) * (1 - ‖w‖ ^ 2)) := by
  rintro z ⟨hz, hzρ⟩
  rw [pseudoDist_eq] at hzρ
  have h0 := TauCeti.pseudoHyperbolicExpr_nonneg z w
  have hA : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rw [mem_ball, dist_eq_norm]
  refine (AnalysisToolkit.norm_sub_le_of_pseudoHyperbolicExpr_le hw hz (hzρ.trans hρ1)
    le_rfl).trans_lt ?_
  rw [div_mul_eq_mul_div]
  exact div_lt_div₀ (mul_lt_mul_of_pos_right hzρ hA) (by linarith)
    (mul_nonneg (h0.trans hzρ.le) hA.le) (by linarith)

/-- Points which are `ε min (1 - |a|, 1 - |b|)` apart are pseudohyperbolically separated. -/
lemma le_pseudoDist_of_mul_min_le {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hab : a ≠ b)
    {ε : ℝ} (hε : 0 < ε) (h : ε * min (1 - ‖a‖) (1 - ‖b‖) ≤ ‖a - b‖) :
    ε / (2 + ε) ≤ pseudoDist a b := by
  wlog hle : 1 - ‖a‖ ≤ 1 - ‖b‖ generalizing a b with H
  · rw [pseudoDist_comm]
    refine H hb ha hab.symm ?_ (le_of_not_ge hle)
    rwa [min_comm, norm_sub_rev]
  rw [min_eq_left hle] at h
  have hden : ‖1 - a * conj b‖ ≤ (1 - ‖a‖ ^ 2) + ‖a - b‖ := by
    have e : 1 - a * conj b = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) + a * conj (a - b) := by
      push_cast
      rw [← Complex.mul_conj', map_sub]
      ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg a])]
    · rw [norm_mul, Complex.norm_conj]
      exact mul_le_of_le_one_left (norm_nonneg _) ha.le
  have hpos : 0 < ‖1 - a * conj b‖ := by
    rw [norm_pos_iff, mul_comm]
    exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha.le hb
  rw [pseudoDist, norm_div, div_le_div_iff₀ (by linarith) hpos]
  have h2 : 1 - ‖a‖ ^ 2 ≤ 2 * (1 - ‖a‖) := by nlinarith [sq_nonneg (1 - ‖a‖)]
  nlinarith [mul_le_mul_of_nonneg_left (hden.trans (add_le_add_left h2 _)) hε.le]

/-- A set is uniformly discrete if and only if it is `δ`-separated for some `δ ∈ (0, 1]`. -/
theorem isUniformlyDiscrete_iff {Λ : Set ℂ} (hΛ : Λ ⊆ ball 0 1) :
    IsUniformlyDiscrete Λ ↔ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ IsDeltaSeparated δ Λ := by
  constructor
  · rintro ⟨δ₀, hδ₀, h⟩
    set δ' := min δ₀ (1 / 2)
    have hδ'0 : 0 < δ' := lt_min hδ₀ (by norm_num)
    have hδ'2 : δ' ≤ 1 / 2 := min_le_right _ _
    refine ⟨δ' / 4, by positivity, by linarith, fun a ha b hb hab ↦ ?_⟩
    wlog hle : 1 - ‖b‖ ≤ 1 - ‖a‖ generalizing a b with H
    · exact (H b hb a ha hab.symm (le_of_not_ge hle)).symm
    refine Set.disjoint_left.2 fun z hza hzb ↦ ?_
    have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 (hΛ ha)
    have hba : ‖b - a‖ < δ' / 2 * (1 - ‖a‖) := by
      rw [mem_ball] at hza hzb
      rw [← dist_eq_norm]
      have := dist_triangle_left b a z
      nlinarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ δ' / 4 by positivity)]
    have hmem : b ∈ hypDisc a δ' := by
      refine ball_subset_hypDisc ha1 hδ'0 (by linarith) ?_
      rw [mem_ball, dist_eq_norm]
      refine hba.trans_le (mul_le_mul ?_ ?_ (by linarith) (by positivity))
      · exact div_le_div_of_nonneg_left hδ'0.le (by linarith) (by linarith)
      · nlinarith [norm_nonneg a]
    have h1 := h b hb a ha hab.symm
    exact absurd (h1.trans_lt hmem.2) (not_lt.2 (min_le_left _ _))
  · rintro ⟨δ, hδ, -, h⟩
    refine ⟨δ / (2 + δ), by positivity, fun a ha b hb hab ↦ ?_⟩
    have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 (hΛ ha)
    have hb1 : ‖b‖ < 1 := mem_ball_zero_iff.1 (hΛ hb)
    have hra : 0 < δ * (1 - ‖a‖) := mul_pos hδ (by linarith)
    have hrb : 0 < δ * (1 - ‖b‖) := mul_pos hδ (by linarith)
    have hd := (disjoint_ball_ball_iff hra hrb).1 (h ha hb hab)
    rw [dist_eq_norm] at hd
    refine le_pseudoDist_of_mul_min_le ha1 hb1 hab hδ ?_
    rcases le_total (1 - ‖a‖) (1 - ‖b‖) with h' | h'
    · rw [min_eq_left h']; linarith
    · rw [min_eq_right h']; linarith

/-- A `δ`-separated set is `δ'`-separated for `δ' ≤ δ`. -/
theorem IsDeltaSeparated.anti {δ δ' : ℝ} {Λ : Set ℂ} (hΛ : Λ ⊆ ball 0 1)
    (h : IsDeltaSeparated δ Λ) (hδ : δ' ≤ δ) : IsDeltaSeparated δ' Λ := by
  refine fun a ha b hb hab ↦ (h ha hb hab).mono (ball_subset_ball ?_) (ball_subset_ball ?_)
  · exact mul_le_mul_of_nonneg_right hδ (sub_nonneg.2 (mem_ball_zero_iff.1 (hΛ ha)).le)
  · exact mul_le_mul_of_nonneg_right hδ (sub_nonneg.2 (mem_ball_zero_iff.1 (hΛ hb)).le)

/-- Subsets of `δ`-separated sets are `δ`-separated. -/
theorem IsDeltaSeparated.mono {δ : ℝ} {Λ Λ' : Set ℂ} (h : IsDeltaSeparated δ Λ) (hΛ : Λ' ⊆ Λ) :
    IsDeltaSeparated δ Λ' := by
  exact Set.PairwiseDisjoint.subset h hΛ

/-- A `δ`-separated set of the unit disc, `δ > 0`, is countable. -/
theorem IsDeltaSeparated.countable {δ : ℝ} {Λ : Set ℂ} (h : IsDeltaSeparated δ Λ) (hδ : 0 < δ)
    (hΛ : Λ ⊆ ball 0 1) : Λ.Countable :=
  Set.PairwiseDisjoint.countable_of_isOpen h (fun _ _ ↦ isOpen_ball) fun _ ha ↦
    nonempty_ball.2 (mul_pos hδ (sub_pos.2 (mem_ball_zero_iff.1 (hΛ ha))))

/-- A subset of a disc of radius `r` in `ℂ` is covered by at most `(2r/δ + 1)²` discs of radius
`δ` centred at its points. -/
theorem exists_subset_encard_le_cover_ball {T : Set ℂ} {δ r : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hT : T ⊆ ball z r) :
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

/-- A set with a bounded number of points in the discs `B(w, (1 - |w|)/2)` centred at its points is
a disjoint union of a bounded number of separated sets, with the separation constant `1/5`. This is
the pigeonhole argument of [4, Section 2.11, Lemma 16]. -/
theorem exists_separated_partition {Λ : Set ℂ} (hΛ : Λ ⊆ ball 0 1) {C : ℕ}
    (h : ∀ w ∈ Λ, (Λ ∩ ball w ((1 - ‖w‖) / 2)).encard ≤ C) :
    ∃ Λs : Fin C → Set ℂ, (∀ i, IsDeltaSeparated (1 / 5) (Λs i)) ∧ Λ = ⋃ i, Λs i ∧
      Pairwise fun i j ↦ Disjoint (Λs i) (Λs j) := by
  induction C generalizing Λ with
  | zero =>
    have h0 : Λ = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw ↦ ?_
      have h1 := h w hw
      rw [Nat.cast_zero, nonpos_iff_eq_zero, encard_eq_zero] at h1
      have hw1 := mem_ball_zero_iff.1 (hΛ hw)
      exact h1.subset ⟨hw, mem_ball_self (by linarith)⟩
    exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, by simp [h0], fun i ↦ i.elim0⟩
  | succ C ih =>
    let B : ℂ → Set ℂ := fun a ↦ ball a (1 / 5 * (1 - ‖a‖))
    obtain ⟨S, hS⟩ := zorn_subset {A : Set ℂ | A ⊆ Λ ∧ A.PairwiseDisjoint B}
      fun c hc hchain ↦ ⟨⋃₀ c, ⟨sUnion_subset fun A hA ↦ (hc hA).1,
        (pairwise_sUnion hchain.directedOn).2 fun A hA ↦ (hc hA).2⟩,
        fun _ ↦ subset_sUnion_of_mem⟩
    have hrest : ∀ w ∈ Λ \ S, ((Λ \ S) ∩ ball w ((1 - ‖w‖) / 2)).encard ≤ C := by
      intro w hw
      have hw1 := mem_ball_zero_iff.1 (hΛ hw.1)
      obtain ⟨b, hbS, hb⟩ : ∃ b ∈ S, ¬ Disjoint (B w) (B b) := by
        by_contra hc
        have hins : insert w S ∈ {A : Set ℂ | A ⊆ Λ ∧ A.PairwiseDisjoint B} :=
          ⟨insert_subset hw.1 hS.prop.1, hS.prop.2.insert fun b hb _ ↦
            by_contra fun h' ↦ hc ⟨b, hb, h'⟩⟩
        exact hw.2 (hS.le_of_ge hins (subset_insert _ _) (mem_insert _ _))
      have hbw : b ∈ ball w ((1 - ‖w‖) / 2) := by
        have hb1 := mem_ball_zero_iff.1 (hΛ (hS.prop.1 hbS))
        have h1 := (disjoint_ball_ball_iff (x := w) (y := b)
          (show 0 < 1 / 5 * (1 - ‖w‖) by linarith)
          (show 0 < 1 / 5 * (1 - ‖b‖) by linarith)).not.1 hb
        have h2 : ‖w‖ - ‖b‖ ≤ dist w b := by
          rw [dist_eq_norm]; exact norm_sub_norm_le _ _
        rw [mem_ball, dist_comm]
        linarith [not_le.1 h1]
      have hsub : insert b ((Λ \ S) ∩ ball w ((1 - ‖w‖) / 2)) ⊆ Λ ∩ ball w ((1 - ‖w‖) / 2) :=
        insert_subset ⟨hS.prop.1 hbS, hbw⟩ (inter_subset_inter_left _ sdiff_subset)
      have h3 := (encard_le_encard hsub).trans (h w hw.1)
      rw [encard_insert_of_notMem fun (hc : b ∈ (Λ \ S) ∩ ball w ((1 - ‖w‖) / 2)) ↦
        hc.1.2 hbS, Nat.cast_add, Nat.cast_one] at h3
      exact (WithTop.add_le_add_iff_right WithTop.one_ne_top).1 h3
    obtain ⟨Λs, hsep, hun, hdis⟩ := ih (sdiff_subset.trans hΛ) hrest
    have hsub : ∀ i, Λs i ⊆ Λ \ S := fun i ↦ hun ▸ subset_iUnion Λs i
    refine ⟨Fin.cons S Λs, Fin.cases hS.prop.2 hsep, ?_, ?_⟩
    · have e : (⋃ i, (Fin.cons S Λs : Fin (C + 1) → Set ℂ) i) = S ∪ ⋃ i, Λs i := by
        ext x
        simp
      rw [e, ← hun, union_sdiff_cancel hS.prop.1]
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact disjoint_sdiff_right.mono_right (hsub j)
      | succ i =>
        induction j using Fin.cases with
        | zero => exact disjoint_sdiff_left.mono_left (hsub i)
        | succ j => exact hdis fun e ↦ hij (congrArg Fin.succ e)

/-! ### Estimates for holomorphic functions and polynomials -/

/-- The submean value inequality for `|g|²` on a disc, `g` holomorphic, in terms of the extended
norm. -/
theorem pi_mul_sq_mul_enorm_sq_le_setLIntegral_ball {g : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball a r)) :
    ENNReal.ofReal (Real.pi * r ^ 2) * ‖g a‖ₑ ^ 2 ≤ ∫⁻ z in ball a r, ‖g z‖ₑ ^ 2 := by
  have h := AnalysisToolkit.ofReal_pi_mul_sq_mul_norm_sq_le_setLIntegral_ball hr hg
  simpa only [ENNReal.ofReal_mul (show (0 : ℝ) ≤ Real.pi * r ^ 2 by positivity),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h

/-- The integral of `|p|²`, `p ∈ 𝒫ₙ`, over the disc `B(0, 1 + 1/n)` is at most `e⁴` times the
integral over the unit disc. -/
theorem setLIntegral_ball_one_add_inv_le {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hp : p.natDegree ≤ n) :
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

/-! ### Lemma 2.6 -/

/-- Inequality (18): `|f(a)|² / k(a, a)` is at most `4/(πδ²)` times the integral of `|f|²` over the
disc `B(a, δ (1 - |a|))`. -/
theorem enorm_sq_div_bergmanKernel_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {a : ℂ} (ha : ‖a‖ < 1) :
    ‖f a‖ₑ ^ 2 / ‖bergmanKernel a a‖ₑ ≤
      ENNReal.ofReal (4 / (Real.pi * δ ^ 2)) * ∫⁻ z in ball a (δ * (1 - ‖a‖)), ‖f z‖ₑ ^ 2 := by
  have hr : 0 < δ * (1 - ‖a‖) := mul_pos hδ (by linarith)
  have hsub : ball a (δ * (1 - ‖a‖)) ⊆ ball 0 1 := by
    refine ball_subset_ball' ?_
    rw [dist_zero_right]
    nlinarith
  have h1 := pi_mul_sq_mul_enorm_sq_le_setLIntegral_ball hr (hf.mono hsub)
  have hA : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  refine le_trans ?_ (mul_le_mul_right h1 _)
  rw [← ofReal_norm (f a), ← ofReal_norm (bergmanKernel a a), norm_bergmanKernel_self,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_div_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : 1 - ‖a‖ ^ 2 ≤ 2 * (1 - ‖a‖) := by nlinarith [sq_nonneg (1 - ‖a‖)]
  have h3 : (1 - ‖a‖ ^ 2) ^ 2 ≤ 4 * (1 - ‖a‖) ^ 2 := by
    nlinarith [mul_le_mul h2 h2 hA.le (by linarith)]
  have e : 4 / (Real.pi * δ ^ 2) * (Real.pi * (δ * (1 - ‖a‖)) ^ 2 * ‖f a‖ ^ 2) =
      ‖f a‖ ^ 2 * (4 * (1 - ‖a‖) ^ 2) := by
    field_simp
  rw [e, div_div_eq_mul_div, div_one]
  exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)

/-- **Lemma 2.6** for the points with `|λ| ≥ r`; `r` may be negative. -/
theorem lemma2_6_radius {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {Λ : Set ℂ} (hΛ : Λ ⊆ ball 0 1)
    (h : IsDeltaSeparated δ Λ) (r : ℝ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    sampleSum bergmanKernel (Λ ∩ {z | r ≤ ‖z‖}) f ≤ ENNReal.ofReal (4 / (Real.pi * δ ^ 2)) *
      ∫⁻ z in {z | r - δ * (1 - r) ≤ ‖z‖ ∧ ‖z‖ < 1}, ‖f z‖ₑ ^ 2 := by
  set Γ := Λ ∩ {z | r ≤ ‖z‖}
  have hΓΛ : Γ ⊆ Λ := inter_subset_left
  have hdisj : Γ.PairwiseDisjoint fun a ↦ ball a (δ * (1 - ‖a‖)) :=
    Set.PairwiseDisjoint.subset h hΓΛ
  have hcount : Γ.Countable := (h.mono hΓΛ).countable hδ (hΓΛ.trans hΛ)
  calc sampleSum bergmanKernel Γ f
      ≤ ∑' a : Γ, ENNReal.ofReal (4 / (Real.pi * δ ^ 2)) *
          ∫⁻ z in ball (a : ℂ) (δ * (1 - ‖(a : ℂ)‖)), ‖f z‖ₑ ^ 2 :=
        tsum_le_tsum fun a ↦
          enorm_sq_div_bergmanKernel_le hδ hδ1 hf (mem_ball_zero_iff.1 (hΛ (hΓΛ a.property)))
    _ = ENNReal.ofReal (4 / (Real.pi * δ ^ 2)) *
          ∫⁻ z in ⋃ a ∈ Γ, ball a (δ * (1 - ‖a‖)), ‖f z‖ₑ ^ 2 := by
        rw [ENNReal.tsum_mul_left, lintegral_biUnion hcount (fun _ _ ↦ measurableSet_ball) hdisj]
    _ ≤ _ := by
        refine mul_le_mul_right (lintegral_mono_set (iUnion₂_subset fun a ha z hz ↦ ?_)) _
        have ha1 := mem_ball_zero_iff.1 (hΛ (hΓΛ ha))
        have har : r ≤ ‖a‖ := ha.2
        rw [mem_ball, dist_eq_norm] at hz
        have h1 : ‖a‖ - ‖z‖ ≤ ‖z - a‖ := by
          rw [norm_sub_rev]; exact norm_sub_norm_le _ _
        have h2 : ‖z‖ ≤ ‖a‖ + ‖z - a‖ := norm_le_norm_add_norm_sub' z a
        refine ⟨?_, ?_⟩
        · nlinarith [mul_le_mul_of_nonneg_left har hδ.le]
        · nlinarith [mul_le_mul_of_nonneg_right hδ1 (sub_nonneg.2 ha1.le)]

/-- **Lemma 2.6**: the local Bessel inequality (17), with `γ' = (1 + δ) γ` and `C = 4/(πδ²)`. The
condition `δ ≤ 1` is missing in the paper. -/
theorem lemma2_6 {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {Λ : Set ℂ} (hΛ : Λ ⊆ ball 0 1)
    (h : IsDeltaSeparated δ Λ) (γ : ℝ) (n : ℕ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    sampleSum bergmanKernel (Λ ∩ annulus γ n) f ≤ ENNReal.ofReal (4 / (Real.pi * δ ^ 2)) *
      ∫⁻ z in annulus ((1 + δ) * γ) n, ‖f z‖ₑ ^ 2 := by
  have e : Λ ∩ annulus γ n = Λ ∩ {z | 1 - γ / n ≤ ‖z‖} := by
    ext z
    exact ⟨fun hz ↦ ⟨hz.1, hz.2.1⟩, fun hz ↦ ⟨hz.1, hz.2, mem_ball_zero_iff.1 (hΛ hz.1)⟩⟩
  have e' : annulus ((1 + δ) * γ) n =
      {z : ℂ | 1 - γ / n - δ * (1 - (1 - γ / n)) ≤ ‖z‖ ∧ ‖z‖ < 1} := by
    have : 1 - (1 + δ) * γ / n = 1 - γ / n - δ * (1 - (1 - γ / n)) := by ring
    simp only [annulus, this]
  rw [e, e']
  exact lemma2_6_radius hδ hδ1 hΛ h _ hf

/-- **Lemma 2.6** for a union of `K` separated sets, with the constant `4K/(πδ²)`. -/
theorem lemma2_6_union {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {K : ℕ} {Λs : Fin K → Set ℂ}
    (hΛ : ∀ i, Λs i ⊆ ball 0 1) (h : ∀ i, IsDeltaSeparated δ (Λs i)) (r : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    sampleSum bergmanKernel ((⋃ i, Λs i) ∩ {z | r ≤ ‖z‖}) f ≤
      ENNReal.ofReal (4 * K / (Real.pi * δ ^ 2)) *
        ∫⁻ z in {z | r - δ * (1 - r) ≤ ‖z‖ ∧ ‖z‖ < 1}, ‖f z‖ₑ ^ 2 := by
  rw [iUnion_inter]
  refine (sampleSum_iUnion_le _).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ lemma2_6_radius hδ hδ1 (hΛ i) (h i) r hf).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 2
  ring_nf

/-- The Bessel inequality for a union of `K` separated sets. -/
theorem sampleSum_iUnion_le_bergmanSq {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {K : ℕ}
    {Λs : Fin K → Set ℂ} (hΛ : ∀ i, Λs i ⊆ ball 0 1) (h : ∀ i, IsDeltaSeparated δ (Λs i))
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    sampleSum bergmanKernel (⋃ i, Λs i) f ≤ ENNReal.ofReal (4 * K / δ ^ 2) * bergmanSq f := by
  have h1 := lemma2_6_union hδ hδ1 hΛ h 0 hf
  have e : (⋃ i, Λs i) ∩ {z : ℂ | 0 ≤ ‖z‖} = ⋃ i, Λs i := by
    simp [norm_nonneg]
  rw [e] at h1
  refine h1.trans ?_
  have e' : 4 * (K : ℝ) / (Real.pi * δ ^ 2) = 4 * K / δ ^ 2 * Real.pi⁻¹ := by
    field_simp
  rw [bergmanSq, e', ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos Real.pi_pos,
    mul_assoc]
  refine mul_le_mul_right (mul_le_mul_right (lintegral_mono_set fun z hz ↦ ?_) _) _
  exact mem_ball_zero_iff.2 hz.2

/-! ### Proposition 2.4 -/

/-- The normalized kernel at `w` is large in the hyperbolic disc around `w`. -/
private lemma ofReal_le_enorm_sq_div {w a : ℂ} (hw : ‖w‖ < 1) {ρ : ℝ} (hρ1 : ρ ≤ 1)
    (ha : a ∈ hypDisc w ρ) :
    ENNReal.ofReal ((1 - ρ ^ 2) ^ 2) ≤
      ‖((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * bergmanKernel a w‖ₑ ^ 2 / ‖bergmanKernel a a‖ₑ := by
  obtain ⟨ha1, had⟩ := ha
  have hA : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hW : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hd0 : 1 - conj w * a ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha1.le hw
  have hD : 0 < ‖1 - a * conj w‖ := by rwa [norm_pos_iff, mul_comm]
  have hid := TauCeti.one_sub_pseudoHyperbolicExpr_sq_of_den_ne_zero hd0
  rw [← pseudoDist_eq, mul_comm (conj w)] at hid
  have h0 : 0 ≤ pseudoDist a w := norm_nonneg _
  have hρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [h0.trans had.le]
  have hle : 1 - ρ ^ 2 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - a * conj w‖ ^ 2 := by
    rw [← hid]
    nlinarith
  rw [← ofReal_norm, ← ofReal_norm (bergmanKernel a a), norm_bergmanKernel_self,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ hρ hle 2).trans_eq ?_)
  rw [bergmanKernel, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hW.le,
    norm_one]
  field_simp

/-- **Proposition 2.4**: the upper sampling inequality for `A²(𝔻)`, finite unions of uniformly
discrete sets, and the number of points in the hyperbolic discs of one radius or of all radii. -/
theorem proposition2_4 {Λ : Set ℂ} (hΛ : Λ ⊆ ball 0 1) :
    List.TFAE [
      ∃ B : ℝ, ∀ f : ℂ → ℂ, MemBergman f →
        sampleSum bergmanKernel Λ f ≤ ENNReal.ofReal B * bergmanSq f,
      ∃ (N : ℕ) (Λs : Fin N → Set ℂ), (∀ i, IsUniformlyDiscrete (Λs i)) ∧ Λ = ⋃ i, Λs i,
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ M : ℕ, ∀ w ∈ ball (0 : ℂ) 1, (Λ ∩ hypDisc w ρ).encard ≤ M,
      ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ M : ℕ, ∀ w ∈ ball (0 : ℂ) 1, (Λ ∩ hypDisc w ρ).encard ≤ M] := by
  tfae_have 1 → 4 := by
    rintro ⟨B, hB⟩ ρ hρ hρ1
    have hc : 0 < (1 - ρ ^ 2) ^ 2 := by
      have : 0 < 1 - ρ ^ 2 := by nlinarith
      positivity
    refine ⟨⌈B / (1 - ρ ^ 2) ^ 2⌉₊, fun w hw ↦ ?_⟩
    have hw1 := mem_ball_zero_iff.1 hw
    obtain ⟨hmem, hnorm⟩ := bergmanSq_bergmanKernel hw1
    have h1 : ENNReal.ofReal ((1 - ρ ^ 2) ^ 2) * ((Λ ∩ hypDisc w ρ).encard : ℝ≥0∞) ≤
        ENNReal.ofReal B := by
      refine (mul_encard_le_sampleSum (K := bergmanKernel)
        (f := fun z ↦ (1 - ‖w‖ ^ 2 : ℝ) * bergmanKernel z w) fun a ha ↦ ?_).trans
        ((sampleSum_mono inter_subset_left).trans ((hB _ hmem).trans_eq (by rw [hnorm, mul_one])))
      exact ofReal_le_enorm_sq_div hw1 hρ1.le ha.2
    have h2 : (Λ ∩ hypDisc w ρ).encard ≠ ⊤ := by
      intro hc'
      rw [hc', ENat.toENNReal_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'] at h1
      exact ENNReal.ofReal_ne_top (top_le_iff.1 h1)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h2
    rw [← hm, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hc.le, ENNReal.ofReal_le_ofReal_iff'] at h1
    rw [← hm, Nat.cast_le]
    rcases h1 with h1 | h1
    · have h3 : (m : ℝ) ≤ B / (1 - ρ ^ 2) ^ 2 := by rwa [le_div_iff₀' hc]
      exact_mod_cast h3.trans (Nat.le_ceil _)
    · have h3 : (m : ℝ) ≤ 0 := nonpos_of_mul_nonpos_right h1 hc
      have h4 : m = 0 := by exact_mod_cast le_antisymm h3 (Nat.cast_nonneg m)
      simp [h4]
  tfae_have 4 → 3 := fun h ↦
    ⟨1 / 2, by norm_num, by norm_num, h _ (by norm_num) (by norm_num)⟩
  tfae_have 3 → 2 := by
    rintro ⟨ρ, hρ, -, M, hM⟩
    refine AnalysisToolkit.isFiniteUnionSeparatedFor_of_encard_le (d := pseudoDist) (N := M)
      (fun a _ b _ ↦ pseudoDist_comm a b) (fun a _ ↦ by simp [pseudoDist]) hρ fun z hz ↦ ?_
    refine (encard_le_encard fun a ha ↦ ?_).trans (hM z (hΛ hz))
    exact ⟨ha.1, mem_ball_zero_iff.1 (hΛ ha.1), pseudoDist_comm z a ▸ ha.2⟩
  tfae_have 2 → 1 := by
    rintro ⟨N, Λs, hd, rfl⟩
    have hsub : ∀ i, Λs i ⊆ ball 0 1 := fun i ↦ (subset_iUnion Λs i).trans hΛ
    choose δs hδs _ hsep using fun i ↦ (isUniformlyDiscrete_iff (hsub i)).1 (hd i)
    obtain ⟨δ, hδ, hδ1, hle⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i, δ ≤ δs i := by
      have h0 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), δ ≤ 1 ∧ ∀ i, δ ≤ δs i :=
        nhdsWithin_le_nhds ((eventually_le_nhds one_pos).and
          (Filter.eventually_all.2 fun i ↦ eventually_le_nhds (hδs i)))
      obtain ⟨δ, h, hpos⟩ := (h0.and self_mem_nhdsWithin).exists
      exact ⟨δ, hpos, h.1, h.2⟩
    exact ⟨4 * N / δ ^ 2, fun f hf ↦ sampleSum_iUnion_le_bergmanSq hδ hδ1 hsub
      (fun i ↦ (hsep i).anti (hsub i) (hle i)) hf.differentiableOn⟩
  tfae_finish

end MZPolynomials
