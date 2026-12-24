/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZPolynomials.Separation

/-!
# Weak limits of sets

Section 2.5 of the paper, first part: weak convergence of sets and convergence of the sampling sums.
The convergence (25) of the paper is not true as it is printed; it is replaced by two inequalities.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- Weak convergence in terms of the discs centred at `0`. -/
theorem weaklyConverges_iff {Λ : ℕ → Set ℂ} {L : Set ℂ} :
    WeaklyConverges Λ L ↔ ∀ r : ℝ, r < 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∀ a ∈ Λ n ∩ closedBall 0 r, ∃ b ∈ L ∩ ball 0 1, dist a b < ε) ∧
        ∀ b ∈ L ∩ closedBall 0 r, ∃ a ∈ Λ n ∩ ball 0 1, dist a b < ε := by
  sorry

/-- The definition with Mathlib's Hausdorff distance is the one for the function `dist`. -/
theorem weaklyConverges_iff_dist {Λ : ℕ → Set ℂ} {L : Set ℂ} :
    WeaklyConverges Λ L ↔ WeaklyConvergesFor dist Λ L := by
  sorry

/-- The Euclidean and the pseudohyperbolic distances give the same weak convergence. -/
theorem weaklyConverges_iff_pseudoDist {Λ : ℕ → Set ℂ} {L : Set ℂ} :
    WeaklyConverges Λ L ↔ WeaklyConvergesFor pseudoDist Λ L := by
  sorry

/-- A bound for the number of points of `Λₙ` in an open disc passes to the weak limit. (The paper
says it for the closed discs, and this is not true.) -/
theorem WeaklyConverges.encard_inter_ball_le {Λ : ℕ → Set ℂ} {L : Set ℂ}
    (h : WeaklyConverges Λ L) {w : ℂ} {r : ℝ} (hr : ball w r ⊆ ball 0 1) {C : ℕ}
    (hC : ∃ᶠ n in atTop, (Λ n ∩ ball w r).encard ≤ C) : (L ∩ ball w r).encard ≤ C := by
  sorry

/-- (25), lower inequality: the sum over a finite part of the limit is at most the lower limit of
the sums over `Λₙ`, in any open set that contains it. -/
theorem WeaklyConverges.le_liminf {Λ : ℕ → Set ℂ} {L : Set ℂ} (h : WeaklyConverges Λ L)
    {U : Set ℂ} (hU : IsOpen U) (hU1 : U ⊆ ball 0 1) {F : ℂ → ℝ≥0∞} (hF : ContinuousOn F U) :
    ∑' a : (L ∩ U : Set ℂ), F a ≤ liminf (fun n ↦ ∑' a : (Λ n ∩ U : Set ℂ), F a) atTop := by
  sorry

/-- (25), upper inequality: if every point of the limit in the compact set `S` attracts at most `K`
points of `Λₙ`, the upper limit of the sums over `Λₙ ∩ S` is at most `K` times the sum over
`L ∩ S`. The set `L` has to be closed in the unit disc: here it is locally finite. -/
theorem WeaklyConverges.limsup_le {Λ : ℕ → Set ℂ} {L : Set ℂ} (h : WeaklyConverges Λ L)
    (hL : ∀ r < 1, (L ∩ closedBall 0 r).Finite) {S : Set ℂ} (hS : IsCompact S)
    (hS1 : S ⊆ ball 0 1) {K : ℕ}
    (hK : ∀ b ∈ L ∩ S, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, (Λ n ∩ ball b ε).encard ≤ K)
    {F : ℂ → ℝ≥0∞} (hF : ContinuousOn F S) :
    limsup (fun n ↦ ∑' a : (Λ n ∩ S : Set ℂ), F a) atTop ≤ K * ∑' a : (L ∩ S : Set ℂ), F a := by
  classical
  obtain ⟨r, hr1, hSr⟩ : ∃ r < 1, S ⊆ closedBall (0 : ℂ) r := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, zero_lt_one, empty_subset _⟩
    · obtain ⟨x, hx, hmax⟩ := hS.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖x‖, mem_ball_zero_iff.1 (hS1 hx), fun y hy ↦ mem_closedBall_zero_iff.2 (hmax hy)⟩
  have hfin : (L ∩ S).Finite := (hL r hr1).subset (inter_subset_inter_right _ hSr)
  set s := hfin.toFinset with hs
  have hsum : ∑' a : (L ∩ S : Set ℂ), F a = ∑ b ∈ s, F b := by
    have : (L ∩ S : Set ℂ) = (s : Set ℂ) := by simp [hs]
    rw [this]; exact Finset.tsum_subtype s F
  rw [hsum]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ≥0∞, η ≠ 0 ∧ (K : ℝ≥0∞) * (s.card * η) ≤ ε := by
    refine ⟨ε / (K * s.card + 1), ?_, ?_⟩
    · simp [ENNReal.div_eq_zero_iff, hε.ne', ENNReal.mul_eq_top]
    · rw [← mul_assoc, ← mul_div_assoc]
      refine ENNReal.div_le_of_le_mul ?_
      rw [mul_comm]; gcongr; exact le_self_add
  have hnear : ∀ b ∈ s, ∃ ρ : ℝ, 0 < ρ ∧ (∀ a ∈ S ∩ ball b ρ, F a ≤ F b + η) ∧
      ∀ᶠ n in atTop, (Λ n ∩ ball b ρ).encard ≤ K := by
    intro b hb
    have hb' : b ∈ L ∩ S := by simpa [hs] using hb
    obtain ⟨ρ₁, h1, hK1⟩ := hK b hb'
    have : ∀ᶠ a in 𝓝[S] b, F a ≤ F b + η := by
      by_cases ht : F b = ∞
      · simp [ht]
      · exact ((hF b hb'.2).eventually_lt_const (ENNReal.lt_add_right ht hη)).mono fun _ ↦ le_of_lt
    obtain ⟨ρ₂, h2, hball⟩ := Metric.mem_nhdsWithin_iff.1 this
    refine ⟨min ρ₁ ρ₂, lt_min h1 h2, fun a ha ↦ hball ⟨?_, ha.1⟩, hK1.mono fun n hn ↦ ?_⟩
    · exact ball_subset_ball (min_le_right _ _) ha.2
    · exact (encard_le_encard (inter_subset_inter_right _
        (ball_subset_ball (min_le_left _ _)))).trans hn
  choose! ρ hρ hρF hρK using hnear
  have hS'c : IsCompact (S \ ⋃ b ∈ s, ball b (ρ b)) :=
    hS.diff (isOpen_biUnion fun _ _ ↦ isOpen_ball)
  set T := L ∩ closedBall (0 : ℂ) ((r + 1) / 2)
  have hT : T.Finite := hL _ (by linarith)
  obtain ⟨δ, hδ, hthick⟩ := hS'c.exists_thickening_subset_open (t := Tᶜ) hT.isClosed.isOpen_compl
    fun x hx hxT ↦ hx.2 (mem_biUnion (x := x) (by simpa [hs] using ⟨hxT.1, hx.1⟩)
      (mem_ball_self (hρ x (by simpa [hs] using ⟨hxT.1, hx.1⟩))))
  have hcov : ∀ᶠ n in atTop, Λ n ∩ S ⊆ ⋃ b ∈ s, (Λ n ∩ S) ∩ ball b (ρ b) := by
    filter_upwards [weaklyConverges_iff.1 h r hr1 (min δ ((1 - r) / 2))
      (lt_min hδ (by linarith))] with n hn a ha
    by_contra hna
    have haS' : a ∈ S \ ⋃ b ∈ s, ball b (ρ b) := by
      refine ⟨ha.2, fun hab ↦ hna ?_⟩
      simp only [mem_iUnion] at hab ⊢
      obtain ⟨b, hb, hab⟩ := hab
      exact ⟨b, hb, ha, hab⟩
    obtain ⟨b, hb, hab⟩ := hn.1 a ⟨ha.1, hSr ha.2⟩
    refine hthick (mem_thickening_iff.2 ⟨a, haS', ?_⟩) ⟨hb.1, ?_⟩
    · rw [dist_comm]; exact hab.trans_le (min_le_left _ _)
    · rw [mem_closedBall, dist_comm]
      have h1 := dist_triangle (0 : ℂ) a b
      have h2 : dist (0 : ℂ) a ≤ r := by rw [dist_comm]; exact hSr ha.2
      have h3 := hab.trans_le (min_le_right _ _)
      linarith
  have hKall : ∀ᶠ n in atTop, ∀ b ∈ s, (Λ n ∩ ball b (ρ b)).encard ≤ K :=
    (Finset.eventually_all s).2 hρK
  refine (limsup_le_of_le (by isBoundedDefault) (a := (K : ℝ≥0∞) * ∑ b ∈ s, (F b + η)) ?_).trans ?_
  · filter_upwards [hcov, hKall] with n h1 h2
    calc ∑' a : (Λ n ∩ S : Set ℂ), F a
        ≤ ∑' a : (⋃ b ∈ s, (Λ n ∩ S) ∩ ball b (ρ b) : Set ℂ), F a :=
          ENNReal.tsum_mono_subtype F h1
      _ ≤ ∑ b ∈ s, ∑' a : ((Λ n ∩ S) ∩ ball b (ρ b) : Set ℂ), F a :=
          ENNReal.tsum_biUnion_le F s _
      _ ≤ ∑ b ∈ s, K * (F b + η) := by
          refine Finset.sum_le_sum fun b hb ↦ ?_
          calc ∑' a : ((Λ n ∩ S) ∩ ball b (ρ b) : Set ℂ), F a
              ≤ ∑' _ : ((Λ n ∩ S) ∩ ball b (ρ b) : Set ℂ), (F b + η) :=
                ENNReal.tsum_le_tsum fun a ↦ hρF b hb a ⟨a.2.1.2, a.2.2⟩
            _ = ((Λ n ∩ S) ∩ ball b (ρ b)).encard * (F b + η) := ENNReal.tsum_set_const _ _
            _ ≤ K * (F b + η) := by
                gcongr
                have := (encard_le_encard (inter_subset_inter_left (ball b (ρ b))
                  (inter_subset_left (s := Λ n) (t := S)))).trans (h2 b hb)
                exact_mod_cast this
      _ = K * ∑ b ∈ s, (F b + η) := (Finset.mul_sum ..).symm
  · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
    gcongr

/-- The convergence of the sampling sums for uniformly separated sets, when the limit has no point
in the boundary of the disc `B`. -/
theorem WeaklyConverges.tendsto_sampleSum {Λ : ℕ → Set ℂ} {L : Set ℂ} (h : WeaklyConverges Λ L)
    (hΛ : ∀ n, Λ n ⊆ ball 0 1) {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ n, IsDeltaSeparated δ (Λ n))
    {c : ℂ} {r : ℝ} (hB : closedBall c r ⊆ ball 0 1) (hL : L ∩ sphere c r = ∅) {f : ℂ → ℂ}
    (hf : ContinuousOn f (ball 0 1)) :
    Tendsto (fun n ↦ sampleSum bergmanKernel (Λ n ∩ closedBall c r) f) atTop
      (𝓝 (sampleSum bergmanKernel (L ∩ closedBall c r) f)) := by
  sorry

/-- The convergence of the sampling sums is false, even for sets with one point, if the limit has a
point in the boundary of the disc `B`. -/
theorem tendsto_sampleSum_printed_false :
    ∃ (Λ : ℕ → Set ℂ) (L : Set ℂ), (∀ n, Λ n ⊆ ball 0 1) ∧ (∀ n, (Λ n).Subsingleton) ∧
      WeaklyConverges Λ L ∧ ¬ Tendsto (fun n ↦ sampleSum bergmanKernel
        (Λ n ∩ closedBall 0 (1 / 2)) fun _ ↦ 1) atTop
        (𝓝 (sampleSum bergmanKernel (L ∩ closedBall 0 (1 / 2)) fun _ ↦ 1)) := by
  sorry

/-- (25) is false: there may be no multiplicities `m(λ)` for which the sums converge, although the
limit has no point in the boundary of `B`. (The sum over a subsequence may converge.) -/
theorem eq25_printed_false :
    ∃ (Λ : ℕ → Set ℂ) (L : Set ℂ), (∀ n, Λ n ⊆ ball 0 1) ∧ (∀ n, (Λ n).encard ≤ 2) ∧
      WeaklyConverges Λ L ∧ L ∩ sphere 0 (1 / 2) = ∅ ∧ ¬ ∃ s : ℝ≥0∞,
        Tendsto (fun n ↦ sampleSum bergmanKernel (Λ n ∩ closedBall 0 (1 / 2)) fun _ ↦ 1) atTop
          (𝓝 s) := by
  sorry

end MZPolynomials
