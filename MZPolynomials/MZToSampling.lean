/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZPolynomials.SamplingToMZ
public import MZPolynomials.UpperMZ
public import MZPolynomials.WeakLimits

/-!
# From Marcinkiewicz–Zygmund inequalities to sampling

Section 2.5 of the paper, second part: Theorem 2.12, and Theorem 1.1. By Proposition 2.7 the sets
`Λₙ` have boundedly many points in the discs of the bulk, so the weak limit is a finite union of
separated sets, which gives the upper sampling inequality. For the lower one the inequality of the
family for a polynomial is split into the points in a disc `B̄(0, r)`, which pass to the weak limit,
the points of the bulk outside it, controlled by Lemma 2.6, and the points near the circle, whose
sum tends to `0`; the polynomials are dense in `A²(𝔻)`.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- Passage to the limit in an inequality with an error term that tends to `0`. -/
private lemma le_mul_of_eventually_le {X k v : ℝ≥0∞} (hk : k ≠ ∞) {u w : ℕ → ℝ≥0∞}
    (h : ∀ᶠ j in atTop, X ≤ k * u j + w j) (hw : Tendsto w atTop (𝓝 0))
    (hu : limsup u atTop ≤ v) : X ≤ k * v := by
  refine (le_limsup_of_frequently_le h.frequently).trans ?_
  refine (ENNReal.limsup_add_le _ _).trans ?_
  rw [hw.limsup_eq, add_zero, ENNReal.limsup_const_mul_of_ne_top hk]
  exact mul_le_mul_right hu _

/-- A number smaller than `1` is smaller than `1 - 3 / φ j` for `j` large. -/
private lemma eventually_lt_one_sub_three_div {φ : ℕ → ℕ} (hφ : StrictMono φ) {x : ℝ}
    (hx : x < 1) : ∀ᶠ j in atTop, x < 1 - 3 / (φ j : ℝ) := by
  have h3 : Tendsto (fun j ↦ 3 / (φ j : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).const_div_atTop 3
  filter_upwards [h3.eventually_lt_const (sub_pos.2 hx)] with j hj
  linarith

/-- The radius `r` of the proof of (27): the mass of `p` outside the disc of radius
`r - δ (1 - r)`, with `δ = 1/5`, is small. -/
private lemma exists_radius_far_le (p : ℂ[X]) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ (ENNReal.ofReal Real.pi)⁻¹ *
      ∫⁻ z in {z | r - 1 / 5 * (1 - r) ≤ ‖z‖ ∧ ‖z‖ < 1}, ‖p.eval z‖ₑ ^ 2 ≤
        ENNReal.ofReal ε * bergmanSq fun z ↦ p.eval z := by
  obtain ⟨γ₁, hγ₁, hsmall⟩ := corollary2_1_small hε
  set M := max p.natDegree 1
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast le_max_right p.natDegree 1
  obtain ⟨γ', hγ'0, hγ'1, hγ'γ⟩ : ∃ γ' : ℝ, 0 < γ' ∧ γ' ≤ 1 ∧ γ' ≤ γ₁ :=
    ⟨min γ₁ 1, lt_min hγ₁ one_pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = 1 - γ' / ((1 + 1 / 5) * M) := ⟨_, rfl⟩
  have hr1 : r < 1 := by
    have : 0 < γ' / ((1 + 1 / 5) * M) := by positivity
    linarith
  have hr0 : 0 ≤ r := by
    have : γ' / ((1 + 1 / 5) * M) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hrann : r - 1 / 5 * (1 - r) = 1 - γ' / M := by
    rw [hrdef]
    field_simp
    ring
  refine ⟨r, hr0, hr1, ?_⟩
  rw [hrann]
  exact hsmall γ' hγ'0 hγ'γ M p (le_max_left _ _)

/-- The sum over the points near the boundary tends to `0` with the degree. -/
private lemma exists_sampleSum_annulus_le (p : ℂ[X]) (B : ℝ) :
    ∃ D : ℝ, ∀ n : ℕ, 4 ≤ n → ∀ Λ : Set ℂ, Λ ⊆ ball 0 1 → UpperMZAt B n Λ →
      sampleSum (bergmanKernelN n) (Λ ∩ annulus 3 n) (fun z ↦ p.eval z) ≤
        ENNReal.ofReal (D / n) := by
  obtain ⟨C₁, hC₁, hcount⟩ := proposition2_7_i (γ := 3) three_pos B
  obtain ⟨Mp, hMp⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (p.continuous.continuousOn)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = Real.exp (-(4 * 3)) / 4 := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  refine ⟨C₁ * Mp ^ 2 / c, fun n hn4 Λ hΛ hup ↦ ?_⟩
  have hn3 : (3 : ℝ) < n := by exact_mod_cast hn4
  have hterm : ∀ a ∈ Λ ∩ annulus 3 n, ‖p.eval a‖ₑ ^ 2 / ‖bergmanKernelN n a a‖ₑ ≤
      ENNReal.ofReal (Mp ^ 2 / (c * n ^ 2)) := by
    intro a ha
    have hk : c * n ^ 2 ≤ ‖bergmanKernelN n a a‖ :=
      hcdef ▸ lemma2_2_ii_lower three_pos hn3 ha.2
    have hk0 : 0 < c * (n : ℝ) ^ 2 := by positivity
    have hfa : ‖p.eval a‖ ≤ Mp := hMp a (mem_closedBall_zero_iff.2 ha.2.2.le)
    rw [← ofReal_norm (p.eval a), ← ofReal_norm (bergmanKernelN n a a),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_div_of_pos (hk0.trans_le hk)]
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
  obtain ⟨hfin, hcard⟩ := hcount n (by omega) Λ hΛ hup
  calc sampleSum (bergmanKernelN n) (Λ ∩ annulus 3 n) (fun z ↦ p.eval z)
      ≤ ∑' _ : (Λ ∩ annulus 3 n : Set ℂ), ENNReal.ofReal (Mp ^ 2 / (c * n ^ 2)) :=
        tsum_le_tsum fun a ↦ hterm a a.property
    _ = ((Λ ∩ annulus 3 n).ncard : ℝ≥0∞) * ENNReal.ofReal (Mp ^ 2 / (c * n ^ 2)) := by
        rw [ENNReal.tsum_set_const, ← hfin.cast_ncard_eq, ENat.toENNReal_coe]
    _ ≤ ENNReal.ofReal (C₁ * Mp ^ 2 / c / n) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
        field_simp

/-- The estimate of the proof of (27) for one degree `n`: only the sum over the points in the disc
of radius `r` remains. -/
private lemma le_sampleSum_disc_add {Λ : Set ℂ} (hΛ : Λ ⊆ ball 0 1) {n C : ℕ}
    (hC : 0 < C) {Λs : Fin C → Set ℂ} (hsep : ∀ i, IsDeltaSeparated (1 / 5) (Λs i))
    (hU : Λ ∩ bulk 3 n = ⋃ i, Λs i) {r A c₃ : ℝ} (hrn : r < 1 - 3 / n) (hA : 0 < A)
    (hc₃ : 0 < c₃) (hker : ∀ z : ℂ, ‖z‖ ≤ 1 - 3 / n →
      c₃ * ‖bergmanKernel z z‖ ≤ ‖bergmanKernelN n z z‖)
    {f : ℂ → ℂ} (hf : MemBergman f) (hfar : (ENNReal.ofReal Real.pi)⁻¹ *
      ∫⁻ z in {z | r - 1 / 5 * (1 - r) ≤ ‖z‖ ∧ ‖z‖ < 1}, ‖f z‖ₑ ^ 2 ≤
        ENNReal.ofReal (A * c₃ * (1 / 5) ^ 2 / (8 * C)) * bergmanSq f)
    {e : ℝ≥0∞} (hann : sampleSum (bergmanKernelN n) (Λ ∩ annulus 3 n) f ≤ e)
    (hlow : ENNReal.ofReal A * bergmanSq f ≤ sampleSum (bergmanKernelN n) Λ f) :
    ENNReal.ofReal (A / 2) * bergmanSq f ≤
      ENNReal.ofReal c₃⁻¹ * sampleSum bergmanKernel (Λ ∩ closedBall 0 r) f + e := by
  set I := Λ ∩ closedBall 0 r
  set II := Λ ∩ bulk 3 n ∩ {z | r ≤ ‖z‖}
  have hcover : Λ ⊆ I ∪ II ∪ (Λ ∩ annulus 3 n) := by
    intro a ha
    rcases le_or_gt ‖a‖ r with h1 | h1
    · exact Or.inl (Or.inl ⟨ha, mem_closedBall_zero_iff.2 h1⟩)
    rcases lt_or_ge ‖a‖ (1 - 3 / n) with h2 | h2
    · exact Or.inl (Or.inr ⟨⟨ha, h2⟩, h1.le⟩)
    · exact Or.inr ⟨ha, h2, mem_ball_zero_iff.1 (hΛ ha)⟩
  have hcomp : ∀ S : Set ℂ, (∀ a ∈ S, ‖a‖ ≤ 1 - 3 / n) →
      sampleSum (bergmanKernelN n) S f ≤
        ENNReal.ofReal c₃⁻¹ * sampleSum bergmanKernel S f := fun S hS ↦
    sampleSum_le_mul_of_kernel_le hc₃ fun a ha ↦ hker a (hS a ha)
  have hIle : sampleSum (bergmanKernelN n) I f ≤
      ENNReal.ofReal c₃⁻¹ * sampleSum bergmanKernel I f :=
    hcomp I fun a ha ↦ (mem_closedBall_zero_iff.1 ha.2).trans hrn.le
  have hIIle : sampleSum (bergmanKernelN n) II f ≤ ENNReal.ofReal (A / 2) * bergmanSq f := by
    refine (hcomp II fun a ha ↦ le_of_lt ha.1.2).trans ?_
    have hΛs : ∀ i, Λs i ⊆ ball 0 1 := fun i ↦
      (subset_iUnion Λs i).trans (hU ▸ inter_subset_left.trans hΛ)
    have h26 := lemma2_6_union (δ := 1 / 5) (by norm_num) (by norm_num) hΛs hsep r
      hf.differentiableOn
    rw [← hU] at h26
    have hconst : ENNReal.ofReal (4 * C / (Real.pi * (1 / 5) ^ 2)) =
        ENNReal.ofReal (4 * C / (1 / 5) ^ 2) * (ENNReal.ofReal Real.pi)⁻¹ := by
      rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos Real.pi_pos, div_div, mul_comm Real.pi]
    rw [hconst, mul_assoc] at h26
    refine (mul_le_mul_right (h26.trans (mul_le_mul_right hfar _)) _).trans_eq ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
    ring
  have htot : ENNReal.ofReal A * bergmanSq f ≤
      ENNReal.ofReal c₃⁻¹ * sampleSum bergmanKernel I f +
        ENNReal.ofReal (A / 2) * bergmanSq f + e :=
    hlow.trans <| (sampleSum_mono hcover).trans <| sampleSum_union_le.trans <|
      add_le_add (sampleSum_union_le.trans (add_le_add hIle hIIle)) hann
  refine (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.bergmanSq_lt_top.ne
      (a := ENNReal.ofReal (A / 2)))).1 ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
    add_right_comm]
  exact htot

/-- The upper limit of the sums over the points of `Λ_{φ j}` in a disc `B̄(0, r)`, `r < 1`. -/
private lemma limsup_sampleSum_disc_le {Λ : ℕ → Set ℂ} {φ : ℕ → ℕ} (hφ : StrictMono φ) {L : Set ℂ}
    (hw : WeaklyConverges (fun j ↦ Λ (φ j)) L) {C : ℕ}
    (hC : ∀ᶠ n in atTop, ∀ z ∈ bulk 3 n, (Λ n ∩ ball z ((1 - ‖z‖) / 2)).encard ≤ C)
    (hLfin : ∀ r < 1, (L ∩ closedBall 0 r).Finite) {r : ℝ} (hr : r < 1) {f : ℂ → ℂ}
    (hf : ContinuousOn f (ball 0 1)) :
    limsup (fun j ↦ sampleSum bergmanKernel (Λ (φ j) ∩ closedBall 0 r) f) atTop ≤
      C * sampleSum bergmanKernel (L ∩ closedBall 0 r) f := by
  have hSball : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
  refine hw.limsup_le hLfin (isCompact_closedBall 0 r) hSball (K := C) (fun b hb ↦ ?_)
    ((continuousOn_enorm_sq_div_bergmanKernel hf).mono hSball)
  have hb1 : ‖b‖ < 1 := mem_ball_zero_iff.1 (hSball hb.2)
  refine ⟨(1 - ‖b‖) / 2, by linarith, ?_⟩
  filter_upwards [eventually_lt_one_sub_three_div hφ hb1, hφ.tendsto_atTop.eventually hC]
    with j hj hjC
  exact hjC b hj

/-- The inequality (27) for one polynomial: the weak limit of the families satisfies the lower
sampling inequality for the polynomials, with a constant that does not depend on the polynomial. -/
private lemma exists_bergmanSq_le_sampleSum_eval {Λ : ℕ → Set ℂ} (h : IsMZBergman Λ) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {L : Set ℂ} (hw : WeaklyConverges (fun j ↦ Λ (φ j)) L) {C : ℕ}
    (hC : ∀ᶠ n in atTop, ∀ z ∈ bulk 3 n, (Λ n ∩ ball z ((1 - ‖z‖) / 2)).encard ≤ C)
    (hpart : ∀ᶠ n in atTop, ∃ Λs : Fin C → Set ℂ,
      (∀ i, IsDeltaSeparated (1 / 5) (Λs i)) ∧ Λ n ∩ bulk 3 n = ⋃ i, Λs i)
    (hC0 : 0 < C) (hLfin : ∀ r < 1, (L ∩ closedBall 0 r).Finite) :
    ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ p : ℂ[X],
      2 * bergmanSq (fun z ↦ p.eval z) ≤
        ENNReal.ofReal A₁ * sampleSum bergmanKernel L (fun z ↦ p.eval z) := by
  obtain ⟨hΛ1, A, B, hA, -, n₀, hmz⟩ := h
  obtain ⟨c₃, hc₃def⟩ : ∃ c₃ : ℝ, c₃ = 1 - Real.exp (-(2 * 3)) * (1 + 2 * 3) := ⟨_, rfl⟩
  have hc₃ : 0 < c₃ := hc₃def ▸ kernelConst_pos three_pos
  refine ⟨4 * C / (A * c₃), by positivity, fun p ↦ ?_⟩
  set f : ℂ → ℂ := fun z ↦ p.eval z
  have hf : MemBergman f := memBergman_eval p
  obtain ⟨r, -, hr1, hfar⟩ :=
    exists_radius_far_le p (ε := A * c₃ * (1 / 5) ^ 2 / (8 * C)) (by positivity)
  -- the points in the disc of radius `r`
  have hup := limsup_sampleSum_disc_le hφ hw hC hLfin hr1 hf.differentiableOn.continuousOn
  -- the points near the boundary
  obtain ⟨D, hD⟩ := exists_sampleSum_annulus_le p B
  have hev : ∀ᶠ j in atTop, ENNReal.ofReal (A / 2) * bergmanSq f ≤
      ENNReal.ofReal c₃⁻¹ * sampleSum bergmanKernel (Λ (φ j) ∩ closedBall 0 r) f +
        ENNReal.ofReal (D / φ j) := by
    filter_upwards [eventually_lt_one_sub_three_div hφ hr1,
      hφ.tendsto_atTop.eventually_ge_atTop (max (max p.natDegree n₀) 4),
      hφ.tendsto_atTop.eventually hpart] with j hj hjn hjp
    obtain ⟨n, hn⟩ : ∃ n, n = φ j := ⟨_, rfl⟩
    rw [← hn] at hj hjn hjp ⊢
    obtain ⟨⟨hpn, hnn₀⟩, hn4⟩ : (p.natDegree ≤ n ∧ n₀ ≤ n) ∧ 4 ≤ n := by
      simpa only [max_le_iff] using hjn
    have hn1 : 1 ≤ n := by omega
    obtain ⟨Λs, hsep, hU⟩ := hjp
    exact le_sampleSum_disc_add (hΛ1 n) hC0 hsep hU hj hA hc₃
      (fun z hz ↦ hc₃def ▸ (lemma2_2_i three_pos hn1 hz).1) hf hfar
      (hD n hn4 (Λ n) (hΛ1 n) fun q hq ↦ ((hmz n hnn₀).2 q hq).2) ((hmz n hnn₀).2 p hpn).1
  -- the limit
  have hDn : Tendsto (fun j ↦ ENNReal.ofReal (D / φ j)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal
      ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).const_div_atTop D)
  have hlim : ENNReal.ofReal (A / 2) * bergmanSq f ≤
      ENNReal.ofReal c₃⁻¹ * (C * sampleSum bergmanKernel L f) :=
    (le_mul_of_eventually_le ENNReal.ofReal_ne_top hev hDn hup).trans <|
      mul_le_mul_right (mul_le_mul_right
        (sampleSum_mono (K := bergmanKernel) (f := f) inter_subset_left) _) _
  have h4 : (2 : ℝ≥0∞) = ENNReal.ofReal (4 / A) * ENNReal.ofReal (A / 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2]
    congr 1
    field_simp
    ring
  have h5 : ENNReal.ofReal (4 * C / (A * c₃)) =
      ENNReal.ofReal (4 / A) * (ENNReal.ofReal c₃⁻¹ * C) := by
    rw [← ENNReal.ofReal_natCast C, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [h4, h5, mul_assoc, mul_assoc, mul_assoc]
  exact mul_le_mul_right hlim _

/-- The density argument: the lower sampling inequality for the polynomials extends to all of
`A²(𝔻)` if the upper one is known. -/
private lemma bergmanSq_le_of_forall_eval {L : Set ℂ} {A₁ BL : ℝ} (hA₁ : 0 < A₁) (hBL0 : 0 < BL)
    (hBL : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) →
      sampleSum bergmanKernel L g ≤ ENNReal.ofReal BL * bergmanSq g)
    (hpoly : ∀ p : ℂ[X], 2 * bergmanSq (fun z ↦ p.eval z) ≤
      ENNReal.ofReal A₁ * sampleSum bergmanKernel L (fun z ↦ p.eval z))
    {f : ℂ → ℂ} (hf : MemBergman f) :
    bergmanSq f ≤ ENNReal.ofReal (2 * A₁) * sampleSum bergmanKernel L f := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hden : 0 < 2 * A₁ * BL + 2 := by positivity
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ε / (2 * A₁ * BL + 2) := ⟨_, rfl⟩
  have hη : 0 < η := hηdef ▸ div_pos (NNReal.coe_pos.2 hε) hden
  obtain ⟨p, hp⟩ := exists_polynomial_bergmanSq_sub_lt hf hη
  have hpd : DifferentiableOn ℂ (fun z ↦ p.eval z) (ball 0 1) :=
    p.differentiable.differentiableOn
  have h1 : bergmanSq f ≤
      2 * bergmanSq (fun z ↦ p.eval z) + 2 * ENNReal.ofReal η := by
    have := bergmanSq_add_le (g := fun z ↦ f z - p.eval z) hpd
    simp only [add_sub_cancel] at this
    exact this.trans (add_le_add_right (mul_le_mul_right hp.le _) _)
  have h2 : sampleSum bergmanKernel L (fun z ↦ p.eval z) ≤
      2 * sampleSum bergmanKernel L f +
        2 * (ENNReal.ofReal BL * ENNReal.ofReal η) := by
    have := sampleSum_add_le (K := bergmanKernel) (Λ := L) (f := f)
      (g := fun z ↦ p.eval z - f z)
    simp only [add_sub_cancel] at this
    have hrev : sampleSum bergmanKernel L (fun z ↦ p.eval z - f z) =
        sampleSum bergmanKernel L (fun z ↦ f z - p.eval z) := by
      unfold sampleSum
      simp only [← ofReal_norm, norm_sub_rev]
    rw [hrev] at this
    refine this.trans (add_le_add_right (mul_le_mul_right ?_ _) _)
    exact (hBL _ (hf.differentiableOn.sub hpd)).trans (mul_le_mul_right hp.le _)
  have hε' : (ε : ℝ≥0∞) = ENNReal.ofReal (2 * A₁ * BL + 2) * ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_mul hden.le, hηdef, mul_div_cancel₀ _ hden.ne',
      ENNReal.ofReal_coe_nnreal]
  calc bergmanSq f
      ≤ ENNReal.ofReal A₁ * sampleSum bergmanKernel L (fun z ↦ p.eval z) +
          2 * ENNReal.ofReal η := h1.trans (add_le_add_left (hpoly p) _)
    _ ≤ ENNReal.ofReal A₁ * (2 * sampleSum bergmanKernel L f +
          2 * (ENNReal.ofReal BL * ENNReal.ofReal η)) + 2 * ENNReal.ofReal η :=
        add_le_add_left (mul_le_mul_right h2 _) _
    _ = ENNReal.ofReal (2 * A₁) * sampleSum bergmanKernel L f + ε := by
        rw [hε', ENNReal.ofReal_add (by positivity) zero_le_two,
          ENNReal.ofReal_mul (mul_nonneg zero_le_two hA₁.le), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat]
        ring

/-- A constant `C` that bounds, for all `n` large, the number of points of `Λₙ` in the discs of
the bulk `B_{1 - 3/n}` and the number of `1/5`-separated sets that cover the bulk. -/
private lemma exists_eventually_card_le_and_partition {Λ : ℕ → Set ℂ} (hΛ1 : ∀ n, Λ n ⊆ ball 0 1)
    {B : ℝ} (hup : ∀ᶠ n in atTop, 1 ≤ n ∧ UpperMZAt B n (Λ n)) :
    ∃ C : ℕ, 0 < C ∧
      (∀ᶠ n in atTop, ∀ z ∈ bulk 3 n, (Λ n ∩ ball z ((1 - ‖z‖) / 2)).encard ≤ C) ∧
      ∀ᶠ n in atTop, ∃ Λs : Fin C → Set ℂ,
        (∀ i, IsDeltaSeparated (1 / 5) (Λs i)) ∧ Λ n ∩ bulk 3 n = ⋃ i, Λs i := by
  obtain ⟨C₀, hC₀⟩ := proposition2_7_ii B
  obtain ⟨C₂, hC₂⟩ := proposition2_7_ii_partition B
  obtain ⟨C, hCdef⟩ : ∃ C, C = C₀ + C₂ + 1 := ⟨_, rfl⟩
  have hC : ∀ᶠ n in atTop, ∀ z ∈ bulk 3 n, (Λ n ∩ ball z ((1 - ‖z‖) / 2)).encard ≤ C :=
    hup.mono fun n hn z hz ↦ (hC₀ n hn.1 (Λ n) (hΛ1 n) hn.2 z hz).trans
      (by exact_mod_cast (by omega : C₀ ≤ C))
  have hpart : ∀ᶠ n in atTop, ∃ Λs : Fin C → Set ℂ,
      (∀ i, IsDeltaSeparated (1 / 5) (Λs i)) ∧ Λ n ∩ bulk 3 n = ⋃ i, Λs i := by
    refine hup.mono fun n hn ↦ ?_
    obtain ⟨Λs, hsep, hU, -⟩ := hC₂ n hn.1 (Λ n) (hΛ1 n) hn.2
    have hle : C₂ ≤ C := by omega
    refine ⟨fun i ↦ if hi : (i : ℕ) < C₂ then Λs ⟨i, hi⟩ else ∅, fun i ↦ ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hsep _
      · exact pairwiseDisjoint_empty
    · rw [hU]
      refine Subset.antisymm (iUnion_subset fun i ↦ ?_) (iUnion_subset fun i ↦ ?_)
      · refine subset_iUnion_of_subset (Fin.castLE hle i) ?_
        simp
      · split_ifs
        · exact subset_iUnion Λs _
        · exact empty_subset _
  exact ⟨C, by omega, hC, hpart⟩

/-- **Theorem 2.12**: if `(Λₙ)` is a Marcinkiewicz–Zygmund family for `𝒫ₙ` in `A²(𝔻)`, a weak limit
of a subsequence of `(Λₙ)` is a sampling set for `A²(𝔻)`. -/
theorem theorem2_12 {Λ : ℕ → Set ℂ} (h : IsMZBergman Λ) {φ : ℕ → ℕ} (hφ : StrictMono φ) {L : Set ℂ}
    (hL : L ⊆ ball 0 1) (hw : WeaklyConverges (fun j ↦ Λ (φ j)) L) : IsSamplingBergman L := by
  have hmz := h
  obtain ⟨hΛ1, A, B, -, -, n₀, hmz⟩ := hmz
  have hup : ∀ᶠ n in atTop, 1 ≤ n ∧ UpperMZAt B n (Λ n) :=
    (eventually_ge_atTop 1).and <|
      (eventually_ge_atTop n₀).mono fun n hn p hp ↦ ((hmz n hn).2 p hp).2
  obtain ⟨C, hC0, hC, hpart⟩ := exists_eventually_card_le_and_partition hΛ1 hup
  -- Step 1: the weak limit is a finite union of separated sets
  have hLC : ∀ w ∈ ball (0 : ℂ) 1, (L ∩ ball w ((1 - ‖w‖) / 2)).encard ≤ C := by
    intro w hw1
    rw [mem_ball_zero_iff] at hw1
    refine hw.encard_inter_ball_le (ball_subset_ball' ?_) (Eventually.frequently ?_)
    · rw [dist_zero_right]
      linarith
    filter_upwards [eventually_lt_one_sub_three_div hφ hw1, hφ.tendsto_atTop.eventually hC]
      with j hj hjC
    exact hjC w hj
  obtain ⟨Λs, hsep, hU, -⟩ := exists_separated_partition hL fun w hw1 ↦ hLC w (hL hw1)
  have hLfin : ∀ r < 1, (L ∩ closedBall 0 r).Finite := fun r hr ↦
    finite_inter_closedBall_of_encard_le (K := C) (fun b hb ↦
      ⟨(1 - ‖b‖) / 2, by linarith [mem_ball_zero_iff.1 hb], hLC b hb⟩) hr
  obtain ⟨BL, hBLdef⟩ : ∃ BL : ℝ, BL = 4 * C / (1 / 5) ^ 2 := ⟨_, rfl⟩
  have hBL0 : 0 < BL := by rw [hBLdef]; positivity
  have hBL : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) →
      sampleSum bergmanKernel L g ≤ ENNReal.ofReal BL * bergmanSq g := fun g hg ↦ by
    have := sampleSum_iUnion_le_bergmanSq (δ := 1 / 5) (by norm_num) (by norm_num)
      (fun i ↦ (subset_iUnion Λs i).trans (hU ▸ hL)) hsep hg
    rwa [← hU, ← hBLdef] at this
  -- Step 2 and density of the polynomials
  obtain ⟨A₁, hA₁, hpoly⟩ :=
    exists_bergmanSq_le_sampleSum_eval h hφ hw hC hpart hC0 hLfin
  have hlow : ∀ f : ℂ → ℂ, MemBergman f →
      bergmanSq f ≤ ENNReal.ofReal (2 * A₁) * sampleSum bergmanKernel L f := fun f hf ↦
    bergmanSq_le_of_forall_eval hA₁ hBL0 hBL hpoly hf
  refine ⟨hL, (2 * A₁)⁻¹, BL, by positivity, hBL0, fun f hf ↦
    ⟨?_, hBL f hf.differentiableOn⟩⟩
  refine (mul_le_mul_right (hlow f hf) _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul]

/-- **Theorem 1.1**: sampling sets for `A²(𝔻)` give Marcinkiewicz–Zygmund families for the
polynomials, and the weak limits of these families are sampling sets. -/
theorem theorem1_1 :
    (∀ Λ : Set ℂ, IsSamplingBergman Λ → ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        IsMZBergman fun n ↦ Λ ∩ bulk γ n) ∧
      ∀ (Λ : ℕ → Set ℂ) (L : Set ℂ), IsMZBergman Λ → L ⊆ ball 0 1 → WeaklyConverges Λ L →
        IsSamplingBergman L :=
  ⟨fun _ h ↦ theorem2_11 h, fun _ _ h hL hw ↦ theorem2_12 h strictMono_id hL hw⟩

end MZPolynomials
