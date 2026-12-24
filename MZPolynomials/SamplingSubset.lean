/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

import AnalysisToolkit.Sequences.Carleson
public import MZPolynomials.Separation

/-!
# Sampling sets contain separated sampling sets

Lemma 2.5 of the paper, which is quoted there from Seip.

## Implementation notes

* One bound `M`, for the number of points of `Λ` in the hyperbolic discs of radius `2/3`, controls
  both the fibres of the map `a ↦ b(a)` and the overlap of the discs `B(a, (1 - |a|)/2)`.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- A point of the disc `B(a, (1 - |a|)/2)` is at pseudohyperbolic distance `< 2/3` from `a`, and
`a` is at the same distance from it. -/
private lemma mem_hypDisc_of_norm_sub_lt {a z : ℂ} (ha : ‖a‖ < 1) (h : ‖z - a‖ < (1 - ‖a‖) / 2) :
    z ∈ hypDisc a (2 / 3) ∧ a ∈ hypDisc z (2 / 3) := by
  have hz : ‖z‖ < 1 := by
    have := norm_le_norm_add_norm_sub' z a
    linarith [norm_nonneg a]
  have hden : 1 - ‖a‖ ≤ ‖1 - z * conj a‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (z * conj a)
    rw [norm_one, norm_mul, Complex.norm_conj] at h1
    nlinarith [norm_nonneg a, mul_le_mul_of_nonneg_right hz.le (norm_nonneg a)]
  have hd : pseudoDist z a < 2 / 3 := by
    rw [pseudoDist, norm_div, div_lt_iff₀ (by linarith)]
    linarith
  have hsymm : pseudoDist a z = pseudoDist z a := by
    rw [pseudoDist_eq, pseudoDist_eq, TauCeti.pseudoHyperbolicExpr_comm]
  exact ⟨⟨hz, hd⟩, ha, hsymm ▸ hd⟩

/-- The oscillation of `f / √k` in a small disc is controlled by the `L²` norm in a larger one. -/
theorem exists_oscillation_le :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 → ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
      ∀ a b : ℂ, ‖a‖ < 1 → ‖b - a‖ ≤ ε * (1 - ‖a‖) →
        ‖((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * f a - ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) * f b‖ₑ ^ 2 ≤
          ENNReal.ofReal (C * ε ^ 2) * ∫⁻ z in ball a ((1 - ‖a‖) / 2), ‖f z‖ₑ ^ 2 := by
  refine ⟨(32 + 200 * 256) / Real.pi, by positivity, fun ε hε hε8 f hf a b ha hab ↦ ?_⟩
  set R := (1 - ‖a‖) / 2 with hR
  have hR0 : 0 < R := by linarith
  set I := ∫⁻ z in ball a R, ‖f z‖ₑ ^ 2 with hI
  rcases eq_or_ne I ⊤ with htop | htop
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  set J := I.toReal
  have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
  have hIJ : I = ENNReal.ofReal J := (ENNReal.ofReal_toReal htop).symm
  have hsub : ball a R ⊆ ball 0 1 := by
    refine ball_subset_ball' ?_
    rw [dist_zero_right]
    linarith [norm_nonneg a]
  have hfR := hf.mono hsub
  have hint : ∫⁻ z in ball a R, ENNReal.ofReal (‖f z‖ ^ 2) = ENNReal.ofReal J := by
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact hIJ
  have hfa : Real.pi * R ^ 2 * ‖f a‖ ^ 2 ≤ J := by
    have h1 := AnalysisToolkit.ofReal_pi_mul_sq_mul_norm_sq_le_setLIntegral_ball hR0 hfR
    rwa [hint, ENNReal.ofReal_le_ofReal_iff hJ0] at h1
  set D := √(256 / (Real.pi * R ^ 4) * J) with hD
  have hderiv : ∀ z ∈ ball a (R / 2), ‖deriv f z‖ ≤ D := by
    intro z hz
    have h1 := AnalysisToolkit.ofReal_norm_deriv_sq_le_setLIntegral_ball hR0 hfR hz
    rw [hint, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    exact Real.le_sqrt_of_sq_le h1
  have hεR : ε * (1 - ‖a‖) = 2 * ε * R := by rw [hR]; ring
  rw [hεR] at hab
  have hεR' : ε * R ≤ R / 8 := by nlinarith
  have hbmem : b ∈ ball a (R / 2) := by
    rw [mem_ball, dist_eq_norm]; linarith
  have hfab : ‖f a - f b‖ ≤ D * (2 * ε * R) := by
    have h1 := (convex_ball a (R / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ hf.differentiableAt (isOpen_ball.mem_nhds
        (hsub (ball_subset_ball (by linarith) hz)))) hderiv hbmem (mem_ball_self (by linarith))
    rw [norm_sub_rev a] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hab (Real.sqrt_nonneg _))
  have hb : ‖b‖ ≤ ‖a‖ + 2 * ε * R := by
    have := norm_le_norm_add_norm_sub' b a
    linarith
  have hab' : |‖a‖ - ‖b‖| ≤ 2 * ε * R :=
    (abs_norm_sub_norm_le a b).trans (norm_sub_rev a b ▸ hab)
  rw [abs_le] at hab'
  have h1 : |‖b‖ ^ 2 - ‖a‖ ^ 2| ≤ 4 * ε * R := by
    rw [abs_le]
    constructor <;> nlinarith [norm_nonneg a, norm_nonneg b]
  have h2 : 1 - ‖b‖ ^ 2 ≤ 5 * R := by
    nlinarith [norm_nonneg b, sq_nonneg (1 - ‖b‖)]
  have h3 : 0 ≤ 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have hmain : ‖((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * f a - ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) * f b‖ ≤
      4 * ε * R * ‖f a‖ + 5 * R * (D * (2 * ε * R)) := by
    have e : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * f a - ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) * f b =
        ((‖b‖ ^ 2 - ‖a‖ ^ 2 : ℝ) : ℂ) * f a + ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) * (f a - f b) := by
      push_cast
      ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h3]
      exact mul_le_mul h2 hfab (norm_nonneg _) (by positivity)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hIJ,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) hmain 2).trans
    (add_sq_le.trans ?_))
  have hD2 : D ^ 2 = 256 / (Real.pi * R ^ 4) * J := Real.sq_sqrt (by positivity)
  have e1 : (4 * ε * R * ‖f a‖) ^ 2 = 16 * ε ^ 2 / Real.pi * (Real.pi * R ^ 2 * ‖f a‖ ^ 2) := by
    field_simp
    ring
  have e2 : (5 * R * (D * (2 * ε * R))) ^ 2 = 100 * ε ^ 2 * R ^ 4 * D ^ 2 := by ring
  have e3 : 100 * ε ^ 2 * R ^ 4 * (256 / (Real.pi * R ^ 4) * J) =
      100 * 256 * ε ^ 2 / Real.pi * J := by
    field_simp
  rw [e1, e2, hD2, e3]
  have h4 := mul_le_mul_of_nonneg_left hfa (show 0 ≤ 16 * ε ^ 2 / Real.pi by positivity)
  have e4 : (32 + 200 * 256) / Real.pi * ε ^ 2 * J =
      2 * (16 * ε ^ 2 / Real.pi * J + 100 * 256 * ε ^ 2 / Real.pi * J) := by ring
  rw [e4]
  linarith

/-- Bounded overlap of the discs `B(a, (1 - |a|)/2)` for a countable set with at most `M` points
in the hyperbolic discs of radius `2/3`. -/
private lemma tsum_setLIntegral_disc_le {Λ : Set ℂ} (hΛ : Λ ⊆ ball 0 1) (hc : Λ.Countable) {M : ℕ}
    (hM : ∀ w ∈ ball (0 : ℂ) 1, (Λ ∩ hypDisc w (2 / 3)).encard ≤ M) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    ∑' a : Λ, ∫⁻ z in ball (a : ℂ) ((1 - ‖(a : ℂ)‖) / 2), ‖f z‖ₑ ^ 2 ≤
      M * ∫⁻ z in ball (0 : ℂ) 1, ‖f z‖ₑ ^ 2 := by
  classical
  have := hc.to_subtype
  set F : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator fun z ↦ ‖f z‖ₑ ^ 2 with hF
  have hFm : Measurable F := by
    have h1 : Measurable ((ball (0 : ℂ) 1).piecewise f 0) :=
      hf.continuousOn.measurable_piecewise continuousOn_const measurableSet_ball
    have e : F = (ball (0 : ℂ) 1).indicator fun z ↦ ‖(ball (0 : ℂ) 1).piecewise f 0 z‖ₑ ^ 2 := by
      refine indicator_congr fun z hz ↦ ?_
      simp only [piecewise_eq_of_mem _ _ _ hz]
    rw [e]
    exact (h1.eNorm.pow_const 2).indicator measurableSet_ball
  have hsub : ∀ a ∈ Λ, ball a ((1 - ‖a‖) / 2) ⊆ ball 0 1 := fun a ha ↦ by
    refine ball_subset_ball' ?_
    rw [dist_zero_right]
    linarith [mem_ball_zero_iff.1 (hΛ ha), norm_nonneg a]
  have hov : ∀ z, {a ∈ Λ | z ∈ ball a ((1 - ‖a‖) / 2)}.encard ≤ M := by
    intro z
    rcases {a ∈ Λ | z ∈ ball a ((1 - ‖a‖) / 2)}.eq_empty_or_nonempty with h0 | ⟨a₀, ha₀, hz₀⟩
    · rw [h0, encard_empty]
      exact zero_le
    refine (encard_le_encard fun a ha ↦ ?_).trans (hM z (hsub a₀ ha₀ hz₀))
    rw [mem_ofPred_eq, mem_ball, dist_eq_norm] at ha
    exact ⟨ha.1, (mem_hypDisc_of_norm_sub_lt (mem_ball_zero_iff.1 (hΛ ha.1)) ha.2).2⟩
  have h := AnalysisToolkit.tsum_setLIntegral_le_of_encard_le volume (Γ := Λ)
    (B := fun a ↦ ball a ((1 - ‖a‖) / 2)) (fun _ _ ↦ measurableSet_ball) hov hFm
  rw [hF, lintegral_indicator measurableSet_ball] at h
  refine le_of_eq_of_le (tsum_congr fun a ↦ ?_) h
  exact setLIntegral_congr_fun measurableSet_ball fun z hz ↦
    (indicator_of_mem (hsub a a.property hz) fun z ↦ ‖f z‖ₑ ^ 2).symm

/-- The term of a point in a sampling sum for the Bergman kernel. -/
private lemma enorm_sq_div_bergmanKernel_self {a : ℂ} (ha : ‖a‖ < 1) (f : ℂ → ℂ) :
    ‖f a‖ₑ ^ 2 / ‖bergmanKernel a a‖ₑ = ‖((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * f a‖ₑ ^ 2 := by
  have hA : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rw [← ofReal_norm (f a), ← ofReal_norm (bergmanKernel a a), norm_bergmanKernel_self,
    ← ofReal_norm (_ * _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_div_of_pos (by positivity), norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hA.le]
  congr 1
  field_simp

/-- `|x|² ≤ 2 |y|² + 2 |x - y|²`. -/
private lemma enorm_sq_le_two_mul_add (x y : ℂ) : ‖x‖ₑ ^ 2 ≤ 2 * ‖y‖ₑ ^ 2 + 2 * ‖x - y‖ₑ ^ 2 := by
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_ofNat 2]
  rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := norm_le_norm_add_norm_sub' x y
  linarith [pow_le_pow_left₀ (norm_nonneg x) h 2, add_sq_le (a := ‖y‖) (b := ‖x - y‖)]

/-- A sum along a map with fibres of at most `M` points. -/
private lemma tsum_comp_le_mul_tsum {α β : Type*} (g : α → β) {M : ℕ}
    (h : ∀ y, (g ⁻¹' {y}).encard ≤ M) (G : β → ℝ≥0∞) : ∑' x, G (g x) ≤ M * ∑' y, G y := by
  rw [← tsum_fiberwise (fun x ↦ G (g x)) g, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun y ↦ ?_
  have e : ∀ x : g ⁻¹' {y}, G (g x) = G y := fun x ↦ congrArg G x.property
  rw [tsum_congr e, ENNReal.tsum_set_const]
  exact mul_le_mul_left ((ENat.toENNReal_le.2 (h y)).trans_eq (ENat.toENNReal_coe M)) _

/-- Absorbing the error term in the lower sampling inequality. -/
private lemma ofReal_mul_le_of_le_add {A c p : ℝ} (hA : 0 < A) (hc : 0 ≤ c) {M : ℕ} (hM : 0 < M)
    (hp : 0 ≤ p) {N S : ℝ≥0∞} (hN : N ≠ ⊤) (hsmall : 2 * c * M * p ≤ A / 2)
    (h : ENNReal.ofReal A * N ≤
      2 * (M * S) + 2 * (ENNReal.ofReal c * (M * (ENNReal.ofReal p * N)))) :
    ENNReal.ofReal (A / (4 * M)) * N ≤ S := by
  rcases eq_or_ne S ⊤ with rfl | hS
  · exact le_top
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [← ENNReal.ofReal_toReal hN, ← ENNReal.ofReal_toReal hS] at h ⊢
  set n := N.toReal
  set s := S.toReal
  have hn : 0 ≤ n := ENNReal.toReal_nonneg
  have hs : 0 ≤ s := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul hA.le,
    ← ENNReal.ofReal_mul hM'.le, ← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_mul hM'.le,
    ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have h1 := mul_le_mul_of_nonneg_right hsmall hn
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- **Lemma 2.5** (Seip): a sampling set for `A²(𝔻)` contains a uniformly discrete set which is also
a sampling set. -/
theorem lemma2_5 {Λ : Set ℂ} (h : IsSamplingBergman Λ) :
    ∃ Λ' ⊆ Λ, IsUniformlyDiscrete Λ' ∧ IsSamplingBergman Λ' := by
  obtain ⟨hΛ, A, B, hA, hB, hs⟩ := h
  have htfae := proposition2_4 hΛ
  have h1 : ∃ B : ℝ, ∀ f : ℂ → ℂ, MemBergman f →
      sampleSum bergmanKernel Λ f ≤ ENNReal.ofReal B * bergmanSq f :=
    ⟨B, fun f hf ↦ (hs f hf).2⟩
  have h14 := htfae.out 1 4
  have h12 := htfae.out 1 2
  obtain ⟨M₀, hM₀⟩ := h14.1 h1 (2 / 3) (by norm_num) (by norm_num)
  set M := M₀ + 1
  have hM : ∀ w ∈ ball (0 : ℂ) 1, (Λ ∩ hypDisc w (2 / 3)).encard ≤ M := fun w hw ↦
    (hM₀ w hw).trans (by exact_mod_cast Nat.le_succ M₀)
  have hcount : Λ.Countable := by
    obtain ⟨N, Λs, hd, hun⟩ := h12.1 h1
    rw [hun]
    refine countable_iUnion fun i ↦ ?_
    have hsub : Λs i ⊆ ball 0 1 := (hun ▸ subset_iUnion Λs i).trans hΛ
    obtain ⟨δ, hδ, -, hsep⟩ := (isUniformlyDiscrete_iff hsub).1 (hd i)
    exact Set.PairwiseDisjoint.countable_of_isOpen hsep (fun _ _ ↦ isOpen_ball) fun a ha ↦
      nonempty_ball.2 (mul_pos hδ (sub_pos.2 (mem_ball_zero_iff.1 (hsub ha))))
  obtain ⟨C, hC, hosc⟩ := exists_oscillation_le
  obtain ⟨ε, hε, hε8, hεA⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧
      2 * (C * ε ^ 2) * M * Real.pi ≤ A / 2 := by
    have h0 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        ε ≤ 1 / 8 ∧ 2 * (C * ε ^ 2) * M * Real.pi ≤ A / 2 := by
      refine nhdsWithin_le_nhds ((eventually_le_nhds (by norm_num)).and ?_)
      have ht : Tendsto (fun ε : ℝ ↦ 2 * (C * ε ^ 2) * M * Real.pi) (𝓝 0) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      exact ht.eventually_le_const (half_pos hA)
    obtain ⟨ε, h, hpos⟩ := (h0.and self_mem_nhdsWithin).exists
    exact ⟨ε, hpos, h.1, h.2⟩
  have hpos : ∀ a ∈ Λ, 0 < 1 - ‖a‖ := fun a ha ↦ sub_pos.2 (mem_ball_zero_iff.1 (hΛ ha))
  set d : ℂ → ℂ → ℝ := fun a b ↦ ‖a - b‖ / min (1 - ‖a‖) (1 - ‖b‖)
  obtain ⟨Λ', hΛ', hsep, hcover⟩ := AnalysisToolkit.exists_subset_separated_cover (d := d) (Γ := Λ)
    (fun a _ b _ ↦ by simp only [d, norm_sub_rev, min_comm]) (fun a _ ↦ by simp [d]) hε
  have hΛ'1 : Λ' ⊆ ball 0 1 := hΛ'.trans hΛ
  have hud : IsUniformlyDiscrete Λ' := by
    refine ⟨ε / (2 + ε), by positivity, fun a ha b hb hab ↦ ?_⟩
    refine le_pseudoDist_of_mul_min_le (mem_ball_zero_iff.1 (hΛ'1 ha))
      (mem_ball_zero_iff.1 (hΛ'1 hb)) hab hε ?_
    exact (le_div_iff₀ (lt_min (hpos a (hΛ' ha)) (hpos b (hΛ' hb)))).1 (hsep a ha b hb hab)
  choose β hβ hβd using fun a : Λ ↦ hcover a a.property
  have hclose : ∀ a : Λ, ‖(a : ℂ) - β a‖ < ε * min (1 - ‖(a : ℂ)‖) (1 - ‖β a‖) := fun a ↦
    (div_lt_iff₀ (lt_min (hpos a a.property) (hpos _ (hΛ' (hβ a))))).1 (hβd a)
  have hfib : ∀ y : Λ', ((fun a : Λ ↦ (⟨β a, hβ a⟩ : Λ')) ⁻¹' {y}).encard ≤ M := by
    intro y
    have hy := hpos y (hΛ' y.property)
    rw [← Subtype.val_injective.encard_image]
    refine (encard_le_encard ?_).trans (hM y (hΛ'1 y.property))
    rintro _ ⟨a, ha, rfl⟩
    have e : β a = y := congrArg Subtype.val ha
    have h2 := hclose a
    rw [e] at h2
    have h3 : ‖(a : ℂ) - y‖ < (1 - ‖(y : ℂ)‖) / 2 := by
      refine h2.trans_le ?_
      refine (mul_le_mul hε8 (min_le_right _ _) (le_min (hpos a a.property).le hy.le)
        (by norm_num)).trans (by linarith)
    exact ⟨a.property, (mem_hypDisc_of_norm_sub_lt (mem_ball_zero_iff.1 (hΛ'1 y.property)) h3).1⟩
  refine ⟨Λ', hΛ', hud, hΛ'1, A / (4 * M), B, by positivity, hB, fun f hf ↦
    ⟨?_, (sampleSum_mono hΛ').trans (hs f hf).2⟩⟩
  set g : ℂ → ℂ := fun z ↦ ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * f z
  have hsum : ∀ S : Set ℂ, S ⊆ ball 0 1 →
      sampleSum bergmanKernel S f = ∑' a : S, ‖g a‖ₑ ^ 2 := fun S hS ↦
    tsum_congr fun a ↦ enorm_sq_div_bergmanKernel_self (mem_ball_zero_iff.1 (hS a.property)) f
  have hπ : ∫⁻ z in ball (0 : ℂ) 1, ‖f z‖ₑ ^ 2 = ENNReal.ofReal Real.pi * bergmanSq f := by
    rw [bergmanSq, ← mul_assoc, ENNReal.mul_inv_cancel
      (ENNReal.ofReal_pos.2 Real.pi_pos).ne' ENNReal.ofReal_ne_top, one_mul]
  have hfirst : ∑' a : Λ, ‖g (β a)‖ₑ ^ 2 ≤ M * ∑' y : Λ', ‖g y‖ₑ ^ 2 :=
    tsum_comp_le_mul_tsum (fun a : Λ ↦ (⟨β a, hβ a⟩ : Λ')) hfib fun y ↦ ‖g y‖ₑ ^ 2
  have hsecond : ∑' a : Λ, ‖g a - g (β a)‖ₑ ^ 2 ≤
      ENNReal.ofReal (C * ε ^ 2) * (M * (ENNReal.ofReal Real.pi * bergmanSq f)) := by
    rw [← hπ]
    refine le_trans ?_ (mul_le_mul_right
      (tsum_setLIntegral_disc_le hΛ hcount hM hf.differentiableOn) _)
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun a ↦ ?_
    refine hosc ε hε hε8 f hf.differentiableOn a (β a) (mem_ball_zero_iff.1 (hΛ a.property)) ?_
    rw [norm_sub_rev]
    exact (hclose a).le.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hε.le)
  have htot : ENNReal.ofReal A * bergmanSq f ≤ 2 * (M * ∑' y : Λ', ‖g y‖ₑ ^ 2) +
      2 * (ENNReal.ofReal (C * ε ^ 2) * (M * (ENNReal.ofReal Real.pi * bergmanSq f))) := by
    refine (hs f hf).1.trans ?_
    rw [hsum Λ hΛ]
    refine (tsum_le_tsum fun a : Λ ↦ enorm_sq_le_two_mul_add (g a) (g (β a))).trans ?_
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    exact add_le_add (mul_le_mul_right hfirst _) (mul_le_mul_right hsecond _)
  rw [hsum Λ' hΛ'1]
  exact ofReal_mul_le_of_le_add hA (by positivity) (Nat.succ_pos M₀) (by positivity)
    hf.bergmanSq_lt_top.ne hεA htot

end MZPolynomials
