/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MZPolynomials.Separation

/-!
# Weak limits of sets

Section 2.5 of the paper, first part: weak convergence of sets and convergence of the sampling
sums. The convergence (25) of the paper is not true as it is printed (`eq25_printed_false`); it is
replaced by two inequalities, one for the lower limit in open sets (`WeaklyConverges.le_liminf`)
and one for the upper limit in compact sets (`WeaklyConverges.limsup_le`), which give the
convergence of the sums for uniformly separated sets (`WeaklyConverges.tendsto_sampleSum`). The
proofs compare the sets in the discs `B̄(0, r)`, `r < 1` (`weaklyConverges_iff`), and use disjoint
discs around the points of a finite part of the limit. See E-08 and E-09 in `NOTEBOOK.md`.
-/

public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-- A point of the segment `[x, b]` is on the circle if `x` is in the closed disc and `b` is
outside. -/
private lemma exists_mem_sphere_dist_le {c x b : ℂ} {r : ℝ} (hx : x ∈ closedBall c r)
    (hb : b ∉ closedBall c r) : ∃ y ∈ sphere c r, dist x y ≤ dist x b := by
  rw [mem_closedBall] at hx hb
  have hg : Continuous fun t : ℝ ↦ dist (AffineMap.lineMap x b t) c :=
    AffineMap.lineMap_continuous.dist continuous_const
  obtain ⟨t, ht, htr⟩ := intermediate_value_Icc zero_le_one hg.continuousOn
    (show r ∈ Icc _ _ by simpa using ⟨hx, (not_le.1 hb).le⟩)
  refine ⟨_, htr, ?_⟩
  rw [dist_left_lineMap, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left dist_nonneg ht.2

/-- The points of `(M ∩ B) ∪ ∂B` are close to `(N ∩ B) ∪ ∂B` if the points of `M` are close to
points of `N`. -/
private lemma exists_dist_lt_of_forall_near {M N : Set ℂ} {c : ℂ} {s ρ ε : ℝ} (hε : 0 < ε)
    (hsρ : closedBall c s ⊆ closedBall 0 ρ)
    (h : ∀ a ∈ M ∩ closedBall 0 ρ, ∃ b ∈ N ∩ ball 0 1, dist a b < ε) :
    ∀ x ∈ M ∩ closedBall c s ∪ sphere c s,
      ∃ y ∈ N ∩ closedBall c s ∪ sphere c s, dist x y < ε := by
  rintro x (hx | hx)
  · obtain ⟨b, hb, hxb⟩ := h x ⟨hx.1, hsρ hx.2⟩
    by_cases hbs : b ∈ closedBall c s
    · exact ⟨b, Or.inl ⟨hb.1, hbs⟩, hxb⟩
    · obtain ⟨y, hy, hxy⟩ := exists_mem_sphere_dist_le hx.2 hbs
      exact ⟨y, Or.inr hy, hxy.trans_lt hxb⟩
  · exact ⟨x, Or.inr hx, by rwa [dist_self]⟩

/-- The Hausdorff distance in the definition of weak convergence is finite. -/
private lemma hausdorffEDist_union_sphere_ne_top (M N : Set ℂ) (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    hausdorffEDist (M ∩ closedBall c r ∪ sphere c r) (N ∩ closedBall c r ∪ sphere c r) ≠ ∞ := by
  have hbdd (P : Set ℂ) : Bornology.IsBounded (P ∩ closedBall c r ∪ sphere c r) :=
    (isBounded_closedBall.subset inter_subset_right).union isBounded_sphere
  have hne (P : Set ℂ) : (P ∩ closedBall c r ∪ sphere c r).Nonempty :=
    (NormedSpace.sphere_nonempty.2 hr).mono subset_union_right
  exact hausdorffEDist_ne_top_of_nonempty_of_bounded (hne M) (hne N) (hbdd M) (hbdd N)

/-- The Hausdorff distance of two sequences of sets tends to `0` if the points of each set are
close to points of the other one. -/
private lemma tendsto_hausdorffDist_zero {A B : ℕ → Set ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∀ x ∈ A n, ∃ y ∈ B n, dist x y < ε) ∧ ∀ y ∈ B n, ∃ x ∈ A n, dist x y < ε) :
    Tendsto (fun n ↦ hausdorffDist (A n) (B n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [h (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg hausdorffDist_nonneg]
  refine (hausdorffDist_le_of_mem_dist (half_pos hε).le (fun x hx ↦ ?_)
    fun y hy ↦ ?_).trans_lt (half_lt_self hε)
  · obtain ⟨y, hy, hxy⟩ := hn.1 x hx
    exact ⟨y, hy, hxy.le⟩
  · obtain ⟨x, hx, hxy⟩ := hn.2 y hy
    exact ⟨x, hx, by rw [dist_comm]; exact hxy.le⟩

/-- Weak convergence in terms of the discs centred at `0`. -/
theorem weaklyConverges_iff {Λ : ℕ → Set ℂ} {L : Set ℂ} :
    WeaklyConverges Λ L ↔ ∀ r : ℝ, r < 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∀ a ∈ Λ n ∩ closedBall 0 r, ∃ b ∈ L ∩ ball 0 1, dist a b < ε) ∧
        ∀ b ∈ L ∩ closedBall 0 r, ∃ a ∈ Λ n ∩ ball 0 1, dist a b < ε := by
  constructor
  · intro h r hr ε hε
    have hm : max r 0 < 1 := max_lt hr zero_lt_one
    obtain ⟨r', hr'⟩ : ∃ r' : ℝ, r' = (1 + max r 0) / 2 := ⟨_, rfl⟩
    have : 0 ≤ max r 0 := le_max_right _ _
    have hr'0 : 0 < r' := by rw [hr']; positivity
    have hr'1 : r' < 1 := by linarith
    obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = min ε (r' - max r 0) := ⟨_, rfl⟩
    have hε'0 : 0 < ε' := hε' ▸ lt_min hε (by linarith)
    have key : ∀ M N : Set ℂ, hausdorffDist (M ∩ closedBall 0 r' ∪ sphere 0 r')
        (N ∩ closedBall 0 r' ∪ sphere 0 r') < ε' →
        ∀ a ∈ M ∩ closedBall 0 r, ∃ b ∈ N ∩ ball 0 1, dist a b < ε := by
      intro M N hd a ha
      have har : dist a 0 ≤ r := ha.2
      have har' : a ∈ closedBall (0 : ℂ) r' :=
        mem_closedBall.2 (har.trans (by linarith [le_max_left r 0]))
      obtain ⟨b, hb, hab⟩ := exists_dist_lt_of_hausdorffDist_lt (x := a) (Or.inl ⟨ha.1, har'⟩) hd
        (hausdorffEDist_union_sphere_ne_top M N 0 hr'0.le)
      rcases hb with hb | hb
      · exact ⟨b, ⟨hb.1, closedBall_subset_ball hr'1 hb.2⟩, hab.trans_le (hε' ▸ min_le_left _ _)⟩
      · rw [mem_sphere] at hb
        have h1 := dist_triangle b a 0
        rw [dist_comm b a] at h1
        linarith [min_le_right ε (r' - max r 0), le_max_left r 0]
    filter_upwards [(h 0 r' hr'0 (closedBall_subset_ball hr'1)).eventually_lt_const hε'0]
      with n hn
    refine ⟨key _ _ hn, fun b hb ↦ ?_⟩
    obtain ⟨a, ha, hab⟩ := key _ _ (hausdorffDist_comm.trans_lt hn) b hb
    exact ⟨a, ha, by rwa [dist_comm]⟩
  · intro h c s _ hsub
    obtain ⟨ρ, hρ, hsρ⟩ := exists_lt_subset_ball isClosed_closedBall hsub
    replace hsρ := hsρ.trans ball_subset_closedBall
    refine tendsto_hausdorffDist_zero fun ε hε ↦ (h ρ hρ ε hε).mono fun n hn ↦
      ⟨exists_dist_lt_of_forall_near hε hsρ hn.1, fun y hy ↦ ?_⟩
    have hn2 : ∀ b ∈ L ∩ closedBall 0 ρ, ∃ a ∈ Λ n ∩ ball 0 1, dist b a < ε := by
      simpa only [dist_comm] using hn.2
    obtain ⟨x, hx, hyx⟩ := exists_dist_lt_of_forall_near hε hsρ hn2 y hy
    exact ⟨x, hx, by rwa [dist_comm]⟩

/-- Weak convergence for a distance `d'` follows from weak convergence for `d` if `d'` is bounded by
a multiple of `d` on every disc `B̄(0, ρ)`, `ρ < 1`. -/
private lemma WeaklyConvergesFor.of_le {d d' : ℂ → ℂ → ℝ} {Λ : ℕ → Set ℂ} {L : Set ℂ}
    (h : WeaklyConvergesFor d Λ L)
    (hd : ∀ ρ : ℝ, ρ < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ x ∈ closedBall (0 : ℂ) ρ, ∀ y ∈ closedBall (0 : ℂ) ρ, d' x y ≤ C * d x y) :
    WeaklyConvergesFor d' Λ L := by
  intro c r hr hsub ε hε
  obtain ⟨ρ, hρ, hsρ⟩ := exists_lt_subset_ball isClosed_closedBall hsub
  replace hsρ := hsρ.trans ball_subset_closedBall
  obtain ⟨C, hC, hCd⟩ := hd ρ hρ
  have hmem : ∀ M : Set ℂ, ∀ x ∈ M ∩ closedBall c r ∪ sphere c r, x ∈ closedBall (0 : ℂ) ρ :=
    fun M x hx ↦ hsρ (hx.elim (fun h ↦ h.2) fun h ↦ sphere_subset_closedBall h)
  have key : ∀ x ∈ closedBall (0 : ℂ) ρ, ∀ y ∈ closedBall (0 : ℂ) ρ, d x y < ε / C →
      d' x y < ε := fun x hx y hy hxy ↦
    (hCd x hx y hy).trans_lt (by rwa [mul_comm, ← lt_div_iff₀ hC])
  filter_upwards [h c r hr hsub (ε / C) (div_pos hε hC)] with n hn
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨y, hy, hxy⟩ := hn.1 x hx
    exact ⟨y, hy, key x (hmem _ x hx) y (hmem _ y hy) hxy⟩
  · obtain ⟨x, hx, hxy⟩ := hn.2 y hy
    exact ⟨x, hx, key x (hmem _ x hx) y (hmem _ y hy) hxy⟩

/-- The comparison of the pseudohyperbolic and the Euclidean distances on `B̄(0, ρ)`. -/
private lemma pseudoDist_bounds {ρ : ℝ} (hρ : ρ < 1) {x y : ℂ} (hx : x ∈ closedBall (0 : ℂ) ρ)
    (hy : y ∈ closedBall (0 : ℂ) ρ) :
    dist x y ≤ 2 * pseudoDist x y ∧ pseudoDist x y ≤ (1 - ρ ^ 2)⁻¹ * dist x y := by
  rw [mem_closedBall_zero_iff] at hx hy
  have hρ0 : 0 ≤ ρ := (norm_nonneg x).trans hx
  have hxy : ‖x * conj y‖ ≤ ρ ^ 2 := by
    rw [norm_mul, RCLike.norm_conj, sq]
    gcongr
  have hρ2 : ρ ^ 2 < 1 := pow_lt_one₀ hρ0 hρ two_ne_zero
  have hlow : 1 - ρ ^ 2 ≤ ‖1 - x * conj y‖ := by
    have := norm_sub_norm_le (1 : ℂ) (x * conj y)
    rw [norm_one] at this
    linarith
  have hup : ‖1 - x * conj y‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith
  have hpos : 0 < ‖1 - x * conj y‖ := lt_of_lt_of_le (by linarith) hlow
  rw [pseudoDist, norm_div, dist_eq_norm]
  constructor
  · rw [← mul_div_assoc, le_div_iff₀ hpos, mul_comm 2]
    gcongr
  · rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) hlow

/-- The definition with Mathlib's Hausdorff distance is the one for the function `dist`. -/
theorem weaklyConverges_iff_dist {Λ : ℕ → Set ℂ} {L : Set ℂ} :
    WeaklyConverges Λ L ↔ WeaklyConvergesFor dist Λ L := by
  constructor
  · intro h c r hr hsub ε hε
    filter_upwards [(h c r hr hsub).eventually_lt_const hε] with n hn
    have hfin := hausdorffEDist_union_sphere_ne_top (Λ n) L c hr.le
    refine ⟨fun x hx ↦ exists_dist_lt_of_hausdorffDist_lt hx hn hfin, fun y hy ↦ ?_⟩
    exact exists_dist_lt_of_hausdorffDist_lt' hy hn hfin
  · exact fun h c r hr hsub ↦ tendsto_hausdorffDist_zero (h c r hr hsub)

/-- The Euclidean and the pseudohyperbolic distances give the same weak convergence. -/
theorem weaklyConverges_iff_pseudoDist {Λ : ℕ → Set ℂ} {L : Set ℂ} :
    WeaklyConverges Λ L ↔ WeaklyConvergesFor pseudoDist Λ L := by
  rw [weaklyConverges_iff_dist]
  constructor
  · refine fun h ↦ h.of_le fun ρ hρ ↦ ?_
    rcases lt_or_ge ρ 0 with h0 | h0
    · exact ⟨1, one_pos, fun x hx ↦ by simp [closedBall_eq_empty.2 h0] at hx⟩
    have : ρ ^ 2 < 1 := pow_lt_one₀ h0 hρ two_ne_zero
    exact ⟨(1 - ρ ^ 2)⁻¹, inv_pos.2 (by linarith), fun x hx y hy ↦ (pseudoDist_bounds hρ hx hy).2⟩
  · exact fun h ↦ h.of_le fun ρ hρ ↦ ⟨2, two_pos, fun x hx y hy ↦ (pseudoDist_bounds hρ hx hy).1⟩

/-- Every point of the weak limit in the unit disc is close to points of `Λₙ`. -/
private lemma WeaklyConverges.eventually_exists_dist_lt {Λ : ℕ → Set ℂ} {L : Set ℂ}
    (h : WeaklyConverges Λ L) {b : ℂ} (hb : b ∈ L) (hb1 : ‖b‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ a ∈ Λ n, dist a b < ε := by
  filter_upwards [weaklyConverges_iff.1 h ‖b‖ hb1 ε hε] with n hn
  obtain ⟨a, ha, hab⟩ := hn.2 b ⟨hb, mem_closedBall_zero_iff.2 le_rfl⟩
  exact ⟨a, ha.1, hab⟩

/-- A finite set in an open set has disjoint discs of one radius inside the open set. -/
private lemma exists_pos_pairwiseDisjoint_ball {U : Set ℂ} (hU : IsOpen U) (t : Finset ℂ)
    (ht : (t : Set ℂ) ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ x ∈ t, ball x δ ⊆ U) ∧ (t : Set ℂ).PairwiseDisjoint (ball · δ) := by
  have h1 : ∀ x ∈ t, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ball x δ ⊆ U := by
    intro x hx
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU x (ht hx)
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
    exact (ball_subset_ball hδ.2.le).trans hsub
  have h2 : ∀ x ∈ t, ∀ y ∈ t, ∀ᶠ δ in 𝓝[>] (0 : ℝ), x ≠ y → Disjoint (ball x δ) (ball y δ) := by
    intro x _ y _
    by_cases hxy : x = y
    · simp [hxy]
    filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.2 hxy))] with δ hδ _
    exact ball_disjoint_ball (by linarith [hδ.2])
  obtain ⟨δ, hδ, h3, h4⟩ := (eventually_mem_nhdsWithin.and (((Finset.eventually_all t).2 h1).and
    ((Finset.eventually_all t).2 fun x hx ↦ (Finset.eventually_all t).2 (h2 x hx)))).exists
  exact ⟨δ, hδ, h3, fun x hx y hy hxy ↦ h4 x hx y hy hxy⟩

/-- A bound for the number of points of `Λₙ` in an open disc passes to the weak limit. (The paper
says it for the closed discs, and this is not true.) -/
theorem WeaklyConverges.encard_inter_ball_le {Λ : ℕ → Set ℂ} {L : Set ℂ}
    (h : WeaklyConverges Λ L) {w : ℂ} {r : ℝ} (hr : ball w r ⊆ ball 0 1) {C : ℕ}
    (hC : ∃ᶠ n in atTop, (Λ n ∩ ball w r).encard ≤ C) : (L ∩ ball w r).encard ≤ C := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨T, hT, hTc⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hcon)
  have hTfin : T.Finite := finite_of_encard_eq_coe (k := C + 1) (by simpa using hTc)
  set t := hTfin.toFinset
  have htT : (t : Set ℂ) = T := hTfin.coe_toFinset
  obtain ⟨δ, hδ, hsub, hdisj⟩ := exists_pos_pairwiseDisjoint_ball isOpen_ball t
    (htT ▸ hT.trans inter_subset_right : (t : Set ℂ) ⊆ ball w r)
  have hev : ∀ᶠ n in atTop, ∀ x ∈ t, ∃ a ∈ Λ n, dist a x < δ := by
    refine (Finset.eventually_all t).2 fun x hx ↦ ?_
    have hx' : x ∈ L ∩ ball w r := hT (htT ▸ hx)
    exact h.eventually_exists_dist_lt hx'.1 (mem_ball_zero_iff.1 (hr hx'.2)) hδ
  obtain ⟨n, hn, hn'⟩ := (hC.and_eventually hev).exists
  choose! a ha haδ using hn'
  have hinj : InjOn a T := by
    intro x hx y hy hxy
    rw [← htT] at hx hy
    by_contra hne
    exact (hdisj hx hy hne).ne_of_mem (mem_ball.2 (haδ x hx)) (mem_ball.2 (haδ y hy)) hxy
  have hmaps : a '' T ⊆ Λ n ∩ ball w r := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← htT] at hx
    exact ⟨ha x hx, hsub x hx (mem_ball.2 (haδ x hx))⟩
  have := (encard_le_encard hmaps).trans hn
  rw [hinj.encard_image, hTc] at this
  exact absurd this (not_le.2 (by exact_mod_cast Nat.lt_succ_self C))

/-- (25), lower inequality: the sum over a finite part of the limit is at most the lower limit of
the sums over `Λₙ`, in any open set that contains it. -/
theorem WeaklyConverges.le_liminf {Λ : ℕ → Set ℂ} {L : Set ℂ} (h : WeaklyConverges Λ L)
    {U : Set ℂ} (hU : IsOpen U) (hU1 : U ⊆ ball 0 1) {F : ℂ → ℝ≥0∞} (hF : ContinuousOn F U) :
    ∑' a : (L ∩ U : Set ℂ), F a ≤ liminf (fun n ↦ ∑' a : (Λ n ∩ U : Set ℂ), F a) atTop := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  set t : Finset ℂ := s.map (Function.Embedding.subtype _) with ht
  have htLU : ∀ x ∈ t, x ∈ L ∩ U := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hx
    exact y.property
  have hst : ∑ a ∈ s, F a = ∑ x : t, F x := by
    rw [Finset.sum_coe_sort t F, ht, Finset.sum_map]
    rfl
  rw [hst]
  refine le_of_forall_lt_imp_le_of_dense fun m hm ↦ le_liminf_of_le (by isBoundedDefault) ?_
  have htend : Tendsto (fun y : t → ℂ ↦ ∑ x, F (y x)) (𝓝 fun x ↦ (x : ℂ)) (𝓝 (∑ x : t, F x)) :=
    tendsto_finsetSum _ fun x _ ↦
      (hF.continuousAt (hU.mem_nhds (htLU x x.property).2)).tendsto.comp
        ((continuous_apply x).tendsto _)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.1 (htend.eventually_const_lt hm)
  obtain ⟨δ₂, hδ₂, hsub, hdisj⟩ := exists_pos_pairwiseDisjoint_ball hU t fun x hx ↦ (htLU x hx).2
  have hev : ∀ᶠ n in atTop, ∀ x ∈ t, ∃ a ∈ Λ n, dist a x < min δ₁ δ₂ :=
    (Finset.eventually_all t).2 fun x hx ↦ h.eventually_exists_dist_lt (htLU x hx).1
      (mem_ball_zero_iff.1 (hU1 (htLU x hx).2)) (lt_min hδ₁ hδ₂)
  filter_upwards [hev] with n hn
  choose! a ha haδ using hn
  have haδ₂ : ∀ x : t, a x ∈ ball (x : ℂ) δ₂ := fun x ↦
    mem_ball.2 ((haδ x x.property).trans_le (min_le_right _ _))
  let g : t → (Λ n ∩ U : Set ℂ) := fun x ↦ ⟨a x, ha x x.property, hsub x x.property (haδ₂ x)⟩
  have hg : Function.Injective g := by
    intro x y hxy
    have hxy' : a x = a y := congrArg Subtype.val hxy
    by_contra hne
    exact (hdisj x.property y.property (Subtype.coe_injective.ne hne)).ne_of_mem
      (haδ₂ x) (haδ₂ y) hxy'
  have hlt : m < ∑ x : t, F (a x) := h1 <| (dist_pi_lt_iff hδ₁).2 fun x ↦
    (haδ x x.property).trans_le (min_le_left _ _)
  refine hlt.le.trans ?_
  rw [← tsum_fintype (L := .unconditional _)]
  exact tsum_comp_le_tsum_of_injective hg fun y ↦ F y

/-- In the proof of the upper inequality: around every point `b` of a finite set there is a small
disc with `F ≤ F b + η` in `S` and at most `K` points of `Λₙ`, for `n` large. -/
private lemma exists_radius_le_add {Λ : ℕ → Set ℂ} {S : Set ℂ} {F : ℂ → ℝ≥0∞}
    (hF : ContinuousOn F S) {s : Finset ℂ} (hsS : ∀ b ∈ s, b ∈ S) {K : ℕ}
    (hK : ∀ b ∈ s, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, (Λ n ∩ ball b ε).encard ≤ K) {η : ℝ≥0∞}
    (hη : η ≠ 0) :
    ∃ ρ : ℂ → ℝ, ∀ b ∈ s, 0 < ρ b ∧ (∀ a ∈ S ∩ ball b (ρ b), F a ≤ F b + η) ∧
      ∀ᶠ n in atTop, (Λ n ∩ ball b (ρ b)).encard ≤ K := by
  have hnear : ∀ b ∈ s, ∃ ρ : ℝ, 0 < ρ ∧ (∀ a ∈ S ∩ ball b ρ, F a ≤ F b + η) ∧
      ∀ᶠ n in atTop, (Λ n ∩ ball b ρ).encard ≤ K := by
    intro b hb
    obtain ⟨ρ₁, h1, hK1⟩ := hK b hb
    have : ∀ᶠ a in 𝓝[S] b, F a ≤ F b + η := by
      by_cases ht : F b = ∞
      · simp [ht]
      · exact ((hF b (hsS b hb)).eventually_lt_const (ENNReal.lt_add_right ht hη)).mono
          fun _ ↦ le_of_lt
    obtain ⟨ρ₂, h2, hball⟩ := Metric.mem_nhdsWithin_iff.1 this
    refine ⟨min ρ₁ ρ₂, lt_min h1 h2, fun a ha ↦ hball ⟨?_, ha.1⟩, hK1.mono fun n hn ↦ ?_⟩
    · exact ball_subset_ball (min_le_right _ _) ha.2
    · exact (encard_le_encard (inter_subset_inter_right _
        (ball_subset_ball (min_le_left _ _)))).trans hn
  choose! ρ hρ using hnear
  exact ⟨ρ, hρ⟩

/-- In the proof of the upper inequality: for `n` large, the points of `Λₙ ∩ S` are in any
neighbourhood `⋃ B(b, ρ b)` of the points of `L ∩ S`. -/
private lemma WeaklyConverges.eventually_subset_biUnion_ball {Λ : ℕ → Set ℂ} {L : Set ℂ}
    (h : WeaklyConverges Λ L) (hL : ∀ r < 1, (L ∩ closedBall 0 r).Finite) {S : Set ℂ}
    (hS : IsCompact S) (hS1 : S ⊆ ball 0 1) {s : Finset ℂ} (hs : (s : Set ℂ) = L ∩ S)
    {ρ : ℂ → ℝ} (hρ : ∀ b ∈ s, 0 < ρ b) :
    ∀ᶠ n in atTop, Λ n ∩ S ⊆ ⋃ b ∈ s, (Λ n ∩ S) ∩ ball b (ρ b) := by
  obtain ⟨r, hr1, hSr⟩ := exists_lt_subset_ball hS.isClosed hS1
  replace hSr := hSr.trans ball_subset_closedBall
  have hmem : ∀ b, b ∈ s ↔ b ∈ L ∩ S := fun b ↦ by rw [← hs, Finset.mem_coe]
  have hS'c : IsCompact (S \ ⋃ b ∈ s, ball b (ρ b)) :=
    hS.diff (isOpen_biUnion fun _ _ ↦ isOpen_ball)
  set T := L ∩ closedBall (0 : ℂ) ((r + 1) / 2)
  have hT : T.Finite := hL _ (by linarith)
  obtain ⟨δ, hδ, hthick⟩ := hS'c.exists_thickening_subset_open (t := Tᶜ) hT.isClosed.isOpen_compl
    fun x hx hxT ↦ hx.2 (mem_biUnion (x := x) ((hmem x).2 ⟨hxT.1, hx.1⟩)
      (mem_ball_self (hρ x ((hmem x).2 ⟨hxT.1, hx.1⟩))))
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

/-- (25), upper inequality: if every point of the limit in the compact set `S` attracts at most `K`
points of `Λₙ`, the upper limit of the sums over `Λₙ ∩ S` is at most `K` times the sum over
`L ∩ S`. The set `L` has to be closed in the unit disc: here it is locally finite. -/
theorem WeaklyConverges.limsup_le {Λ : ℕ → Set ℂ} {L : Set ℂ} (h : WeaklyConverges Λ L)
    (hL : ∀ r < 1, (L ∩ closedBall 0 r).Finite) {S : Set ℂ} (hS : IsCompact S)
    (hS1 : S ⊆ ball 0 1) {K : ℕ}
    (hK : ∀ b ∈ L ∩ S, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, (Λ n ∩ ball b ε).encard ≤ K)
    {F : ℂ → ℝ≥0∞} (hF : ContinuousOn F S) :
    limsup (fun n ↦ ∑' a : (Λ n ∩ S : Set ℂ), F a) atTop ≤ K * ∑' a : (L ∩ S : Set ℂ), F a := by
  obtain ⟨r, hr1, hSr⟩ := exists_lt_subset_ball hS.isClosed hS1
  have hfin : (L ∩ S).Finite :=
    (hL r hr1).subset (inter_subset_inter_right _ (hSr.trans ball_subset_closedBall))
  set s := hfin.toFinset
  have hs : (s : Set ℂ) = L ∩ S := hfin.coe_toFinset
  have hsum : ∑' a : (L ∩ S : Set ℂ), F a = ∑ b ∈ s, F b := by
    rw [← hs]; exact Finset.tsum_subtype s F
  rw [hsum]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ≥0∞, η ≠ 0 ∧ (K : ℝ≥0∞) * (s.card * η) ≤ ε := by
    refine ⟨ε / (K * s.card + 1), ?_, ?_⟩
    · simp [ENNReal.div_eq_zero_iff, hε.ne', ENNReal.mul_eq_top]
    · rw [← mul_assoc, ← mul_div_assoc]
      refine ENNReal.div_le_of_le_mul ?_
      rw [mul_comm]; gcongr; exact le_self_add
  have hsLS : ∀ b ∈ s, b ∈ L ∩ S := fun b hb ↦ hs ▸ Finset.mem_coe.2 hb
  obtain ⟨ρ, hρ⟩ := exists_radius_le_add hF (fun b hb ↦ (hsLS b hb).2)
    (fun b hb ↦ hK b (hsLS b hb)) hη
  have hρF := fun b hb ↦ (hρ b hb).2.1
  have hρK := fun b hb ↦ (hρ b hb).2.2
  have hcov := h.eventually_subset_biUnion_ball hL hS hS1 hs fun b hb ↦ (hρ b hb).1
  have hKall : ∀ᶠ n in atTop, ∀ b ∈ s, (Λ n ∩ ball b (ρ b)).encard ≤ K :=
    (Finset.eventually_all s).2 hρK
  refine (limsup_le_of_le (by isBoundedDefault) (a := (K : ℝ≥0∞) * ∑ b ∈ s, (F b + η)) ?_).trans ?_
  · filter_upwards [hcov, hKall] with n h1 h2
    calc ∑' a : (Λ n ∩ S : Set ℂ), F a
        ≤ ∑' a : (⋃ b ∈ s, (Λ n ∩ S) ∩ ball b (ρ b) : Set ℂ), F a :=
          tsum_mono_subtype F h1
      _ ≤ ∑ b ∈ s, ∑' a : ((Λ n ∩ S) ∩ ball b (ρ b) : Set ℂ), F a :=
          tsum_biUnion_le F s _
      _ ≤ ∑ b ∈ s, K * (F b + η) := by
          refine Finset.sum_le_sum fun b hb ↦ ?_
          calc ∑' a : ((Λ n ∩ S) ∩ ball b (ρ b) : Set ℂ), F a
              ≤ ∑' _ : ((Λ n ∩ S) ∩ ball b (ρ b) : Set ℂ), (F b + η) :=
                tsum_le_tsum fun a ↦ hρF b hb a ⟨a.property.1.2, a.property.2⟩
            _ = ((Λ n ∩ S) ∩ ball b (ρ b)).encard * (F b + η) := ENNReal.tsum_set_const _ _
            _ ≤ K * (F b + η) := by
                gcongr
                have := (encard_le_encard (inter_subset_inter_left (ball b (ρ b))
                  (inter_subset_left (s := Λ n) (t := S)))).trans (h2 b hb)
                exact_mod_cast this
      _ = K * ∑ b ∈ s, (F b + η) := (Finset.mul_sum ..).symm
  · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
    gcongr

/-- A set with a bounded number of points in a neighbourhood of every point of the unit disc is
finite in every disc `B̄(0, r)`, `r < 1`. -/
theorem finite_inter_closedBall_of_encard_le {L : Set ℂ} {K : ℕ}
    (hL : ∀ b ∈ ball (0 : ℂ) 1, ∃ ε : ℝ, 0 < ε ∧ (L ∩ ball b ε).encard ≤ K) {r : ℝ}
    (hr : r < 1) : (L ∩ closedBall 0 r).Finite := by
  choose! ε hε hK using hL
  have hmem : ∀ b ∈ closedBall (0 : ℂ) r, b ∈ ball (0 : ℂ) 1 := fun b hb ↦
    closedBall_subset_ball hr hb
  obtain ⟨t, ht, hcov⟩ := (isCompact_closedBall (0 : ℂ) r).elim_nhds_subcover
    (fun b ↦ ball b (ε b)) fun b hb ↦ ball_mem_nhds b (hε b (hmem b hb))
  have : (⋃ b ∈ t, L ∩ ball b (ε b)).Finite :=
    t.finite_toSet.biUnion fun b hb ↦ finite_of_encard_le_coe (hK b (hmem b (ht b hb)))
  refine this.subset fun x hx ↦ ?_
  obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (hcov hx.2)
  exact mem_iUnion₂.2 ⟨b, hb, hx.1, hxb⟩

/-- The terms of the sampling sums of the Bergman space depend continuously on the point. -/
theorem continuousOn_enorm_sq_div_bergmanKernel {f : ℂ → ℂ} (hf : ContinuousOn f (ball 0 1)) :
    ContinuousOn (fun z ↦ ‖f z‖ₑ ^ 2 / ‖bergmanKernel z z‖ₑ) (ball 0 1) := by
  have h : ContinuousOn (fun z : ℂ ↦ ENNReal.ofReal (‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2))
      (ball 0 1) :=
    ENNReal.continuous_ofReal.comp_continuousOn <| (hf.norm.pow 2).mul
      (Continuous.continuousOn (by fun_prop))
  refine h.congr fun z hz ↦ ?_
  have hz1 : 0 < 1 - ‖z‖ ^ 2 := by
    have := pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.1 hz) two_ne_zero
    linarith
  have hk : 0 < 1 / (1 - ‖z‖ ^ 2) ^ 2 := by positivity
  simp only [← ofReal_norm, norm_bergmanKernel_self]
  rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_div_of_pos hk, div_div_eq_mul_div,
    div_one]

/-- The convergence of the sampling sums for uniformly separated sets, when the limit has no point
in the boundary of the disc `B`. -/
theorem WeaklyConverges.tendsto_sampleSum {Λ : ℕ → Set ℂ} {L : Set ℂ} (h : WeaklyConverges Λ L)
    (hΛ : ∀ n, Λ n ⊆ ball 0 1) {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ n, IsDeltaSeparated δ (Λ n))
    {c : ℂ} {r : ℝ} (hB : closedBall c r ⊆ ball 0 1) (hL : L ∩ sphere c r = ∅) {f : ℂ → ℂ}
    (hf : ContinuousOn f (ball 0 1)) :
    Tendsto (fun n ↦ sampleSum bergmanKernel (Λ n ∩ closedBall c r) f) atTop
      (𝓝 (sampleSum bergmanKernel (L ∩ closedBall c r) f)) := by
  have hloc : ∀ b ∈ ball (0 : ℂ) 1, ∃ ε : ℝ, 0 < ε ∧ ball b ε ⊆ ball 0 1 ∧
      ∀ n, (Λ n ∩ ball b ε).encard ≤ (1 : ℕ) := by
    intro b hb
    rw [mem_ball_zero_iff] at hb
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min ((1 - ‖b‖) / 2) (δ * (1 - ‖b‖) / 4) := ⟨_, rfl⟩
    have h1 : ε ≤ (1 - ‖b‖) / 2 := hε ▸ min_le_left _ _
    have h2 : ε ≤ δ * (1 - ‖b‖) / 4 := hε ▸ min_le_right _ _
    have : 0 < 1 - ‖b‖ := by linarith
    refine ⟨ε, hε ▸ lt_min (by positivity) (by positivity), ball_subset_ball' ?_, fun n ↦ ?_⟩
    · rw [dist_zero_right]
      linarith
    rw [Nat.cast_one, encard_le_one_iff]
    intro a a' ha ha'
    by_contra hne
    have hna : ‖a‖ ≤ ‖b‖ + ε := by
      have := norm_le_norm_add_norm_sub' a b
      rw [← dist_eq_norm] at this
      linarith [mem_ball.1 ha.2]
    have hpos : ∀ x ∈ Λ n, 0 < δ * (1 - ‖x‖) := fun x hx ↦
      mul_pos hδ (sub_pos.2 (mem_ball_zero_iff.1 (hΛ n hx)))
    have hfar : a' ∉ ball a (δ * (1 - ‖a‖)) := fun hc ↦
      (hsep n ha.1 ha'.1 hne).ne_of_mem hc (mem_ball_self (hpos a' ha'.1)) rfl
    rw [mem_ball, not_lt] at hfar
    have h3 : δ * ((1 - ‖b‖) / 2) ≤ δ * (1 - ‖a‖) := by gcongr; linarith
    have h4 := dist_triangle_right a' a b
    linarith [mem_ball.1 ha.2, mem_ball.1 ha'.2]
  have hLloc : ∀ b ∈ ball (0 : ℂ) 1, ∃ ε : ℝ, 0 < ε ∧ (L ∩ ball b ε).encard ≤ (1 : ℕ) := by
    intro b hb
    obtain ⟨ε, hε, hsub, hn⟩ := hloc b hb
    exact ⟨ε, hε, h.encard_inter_ball_le hsub (Frequently.of_forall hn)⟩
  have hF := continuousOn_enorm_sq_div_bergmanKernel hf
  have hU : ball c r ⊆ ball 0 1 := ball_subset_closedBall.trans hB
  have hLB : L ∩ closedBall c r = L ∩ ball c r := by
    rw [← ball_union_sphere, inter_union_distrib_left, hL, union_empty]
  have hlow := h.le_liminf isOpen_ball hU (hF.mono hU)
  have hup := h.limsup_le (fun ρ hρ ↦ finite_inter_closedBall_of_encard_le hLloc hρ)
    (isCompact_closedBall c r) hB (K := 1)
    (fun b hb ↦ by
      obtain ⟨ε, hε, _, hn⟩ := hloc b (hB hb.2)
      exact ⟨ε, hε, Eventually.of_forall hn⟩)
    (hF.mono hB)
  rw [Nat.cast_one, one_mul] at hup
  unfold sampleSum
  refine tendsto_of_le_liminf_of_limsup_le ?_ hup
  rw [hLB]
  exact hlow.trans (liminf_le_liminf (Eventually.of_forall fun n ↦
    tsum_mono_subtype (fun z ↦ ‖f z‖ₑ ^ 2 / ‖bergmanKernel z z‖ₑ)
      (inter_subset_inter_right _ ball_subset_closedBall)))

/-- Weak convergence of sets of the unit disc follows from uniform closeness. -/
private lemma weaklyConverges_of_forall_near {Λ : ℕ → Set ℂ} {L : Set ℂ}
    (hΛ : ∀ n, Λ n ⊆ ball 0 1) (hL : L ⊆ ball 0 1)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∀ a ∈ Λ n, ∃ b ∈ L, dist a b < ε) ∧ ∀ b ∈ L, ∃ a ∈ Λ n, dist a b < ε) :
    WeaklyConverges Λ L := by
  refine weaklyConverges_iff.2 fun r _ ε hε ↦ (h ε hε).mono fun n hn ↦
    ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨b, hb, hab⟩ := hn.1 a ha.1
    exact ⟨b, ⟨hb, hL hb⟩, hab⟩
  · obtain ⟨a, ha, hab⟩ := hn.2 b hb.1
    exact ⟨a, ⟨ha, hΛ n ha⟩, hab⟩

/-- The convergence of the sampling sums is false, even for sets with one point, if the limit has a
point in the boundary of the disc `B`. -/
theorem tendsto_sampleSum_printed_false :
    ∃ (Λ : ℕ → Set ℂ) (L : Set ℂ), (∀ n, Λ n ⊆ ball 0 1) ∧ L ⊆ ball 0 1 ∧
      (∀ n, (Λ n).Subsingleton) ∧
      WeaklyConverges Λ L ∧ ¬ Tendsto (fun n ↦ sampleSum bergmanKernel
        (Λ n ∩ closedBall 0 (1 / 2)) fun _ ↦ 1) atTop
        (𝓝 (sampleSum bergmanKernel (L ∩ closedBall 0 (1 / 2)) fun _ ↦ 1)) := by
  set x : ℕ → ℝ := fun n ↦ 1 / 2 + 1 / (n + 4) with hx
  have hx0 : ∀ n, 1 / 2 < x n := fun n ↦ by
    have : (0 : ℝ) < 1 / (n + 4) := by positivity
    simp only [hx]; linarith
  have hx1 : ∀ n, x n < 1 := fun n ↦ by
    have : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := by
      gcongr; linarith [n.cast_nonneg (α := ℝ)]
    simp only [hx]; linarith
  have hnorm : ∀ n, ‖(x n : ℂ)‖ = x n := fun n ↦
    Complex.norm_of_nonneg (by linarith [hx0 n])
  have hΛ : ∀ n, ({(x n : ℂ)} : Set ℂ) ⊆ ball 0 1 := fun n ↦ by
    rw [singleton_subset_iff, mem_ball_zero_iff, hnorm]
    exact hx1 n
  have htend : Tendsto (fun n ↦ (x n : ℂ)) atTop (𝓝 ((1 / 2 : ℝ) : ℂ)) := by
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    have h4 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa [hx] using h4.const_add (1 / 2 : ℝ)
  have hLball : ({((1 / 2 : ℝ) : ℂ)} : Set ℂ) ⊆ ball 0 1 := by
    rw [singleton_subset_iff, mem_ball_zero_iff, Complex.norm_of_nonneg (by norm_num)]
    norm_num
  refine ⟨fun n ↦ {(x n : ℂ)}, {((1 / 2 : ℝ) : ℂ)}, hΛ, hLball, fun n ↦ subsingleton_singleton,
    ?_, ?_⟩
  · refine weaklyConverges_of_forall_near hΛ hLball fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.1 htend ε hε] with n hn
    simpa using hn
  have h0 : ∀ n, ({(x n : ℂ)} ∩ closedBall 0 (1 / 2) : Set ℂ) = ∅ := fun n ↦ by
    rw [singleton_inter_eq_empty, mem_closedBall_zero_iff, hnorm, not_le]
    exact hx0 n
  have hL : ({((1 / 2 : ℝ) : ℂ)} ∩ closedBall 0 (1 / 2) : Set ℂ) = {((1 / 2 : ℝ) : ℂ)} := by
    rw [inter_eq_left, singleton_subset_iff, mem_closedBall_zero_iff,
      Complex.norm_of_nonneg (by norm_num)]
  have hsum0 : ∀ n, sampleSum bergmanKernel ({(x n : ℂ)} ∩ closedBall 0 (1 / 2)) (fun _ ↦ 1) = 0 :=
    fun n ↦ by
      unfold sampleSum
      rw [h0, tsum_empty]
  intro hcon
  simp only [hsum0, hL] at hcon
  have := tendsto_nhds_unique hcon tendsto_const_nhds
  unfold sampleSum at this
  rw [tsum_singleton ((1 / 2 : ℝ) : ℂ) fun z ↦ ‖(1 : ℂ)‖ₑ ^ 2 / ‖bergmanKernel z z‖ₑ] at this
  exact (ENNReal.div_ne_zero.2 ⟨(by simp : ‖(1 : ℂ)‖ₑ ^ 2 ≠ 0), eNorm_ne_top⟩) this

/-- (25) is false: there may be no multiplicities `m(λ)` for which the sums converge, although the
limit has no point in the boundary of `B`. (The sum over a subsequence may converge.) -/
theorem eq25_printed_false :
    ∃ (Λ : ℕ → Set ℂ) (L : Set ℂ), (∀ n, Λ n ⊆ ball 0 1) ∧ L ⊆ ball 0 1 ∧
      (∀ n, (Λ n).encard ≤ 2) ∧ WeaklyConverges Λ L ∧ L ∩ sphere 0 (1 / 2) = ∅ ∧ ¬ ∃ s : ℝ≥0∞,
        Tendsto (fun n ↦ sampleSum bergmanKernel (Λ n ∩ closedBall 0 (1 / 2)) fun _ ↦ 1) atTop
          (𝓝 s) := by
  set x : ℕ → ℂ := fun n ↦ (((n : ℝ) + 3)⁻¹ : ℝ)
  set Λ : ℕ → Set ℂ := fun n ↦ if Even n then {0} else {0, x n} with hΛdef
  have hnorm : ∀ n, ‖x n‖ = ((n : ℝ) + 3)⁻¹ := fun n ↦ Complex.norm_of_nonneg (by positivity)
  have hx2 : ∀ n, ‖x n‖ ≤ 1 / 2 := fun n ↦ by
    rw [hnorm, one_div]
    exact inv_anti₀ two_pos (by linarith [n.cast_nonneg (α := ℝ)])
  have hx0 : ∀ n, (0 : ℂ) ≠ x n := fun n h ↦ by
    have h1 := hnorm n
    rw [← h, norm_zero] at h1
    exact absurd h1.symm (by positivity)
  have hsub : ∀ n, Λ n ⊆ {0, x n} := fun n ↦ by
    simp only [hΛdef]
    split_ifs
    · simp
    · exact Subset.rfl
  have h0mem : ∀ n, (0 : ℂ) ∈ Λ n := fun n ↦ by
    simp only [hΛdef]
    split_ifs <;> simp
  have hhalf : ∀ n, Λ n ⊆ closedBall 0 (1 / 2) := fun n a ha ↦ by
    rcases hsub n ha with rfl | rfl
    · exact mem_closedBall_self (by norm_num)
    · exact mem_closedBall_zero_iff.2 (hx2 n)
  have hΛ : ∀ n, Λ n ⊆ ball 0 1 := fun n ↦
    (hhalf n).trans (closedBall_subset_ball (by norm_num))
  have htend : Tendsto x atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    exact (Complex.continuous_ofReal.tendsto 0).comp h3
  refine ⟨Λ, {0}, hΛ, by simp, fun n ↦ ?_, ?_, ?_, ?_⟩
  · exact (encard_le_encard (hsub n)).trans (encard_pair (hx0 n)).le
  · refine weaklyConverges_of_forall_near hΛ (by simp) fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.1 htend ε hε] with n hn
    refine ⟨fun a ha ↦ ⟨0, rfl, ?_⟩, fun b hb ↦ ⟨0, h0mem n, by rw [hb, dist_self]; exact hε⟩⟩
    rcases hsub n ha with rfl | rfl
    · rwa [dist_self]
    · exact hn
  · rw [singleton_inter_eq_empty, mem_sphere, dist_self]
    norm_num
  rintro ⟨s, hs⟩
  set F : ℂ → ℝ≥0∞ := fun z ↦ ‖(1 : ℂ)‖ₑ ^ 2 / ‖bergmanKernel z z‖ₑ with hF
  have hF0 : F 0 = 1 := by simp [hF, bergmanKernel]
  have hsum : ∀ n, sampleSum bergmanKernel (Λ n ∩ closedBall 0 (1 / 2)) (fun _ ↦ 1) =
      ∑' a : Λ n, F a := fun n ↦ by
    rw [inter_eq_left.2 (hhalf n)]
    rfl
  simp only [hsum] at hs
  have heven : ∀ k, ∑' a : Λ (2 * k), F a = 1 := fun k ↦ by
    have : Λ (2 * k) = {0} := ite_eq_left (even_two_mul k)
    rw [this, tsum_singleton (0 : ℂ) F, hF0]
  have hodd : ∀ k, ∑' a : Λ (2 * k + 1), F a = 1 + F (x (2 * k + 1)) := fun k ↦ by
    have : Λ (2 * k + 1) = (({0, x (2 * k + 1)} : Finset ℂ) : Set ℂ) := by
      rw [Finset.coe_pair]
      exact ite_eq_right (Nat.not_even_two_mul_add_one k)
    rw [this, Finset.tsum_subtype' _ F, Finset.sum_pair (hx0 _), hF0]
  have h2k : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_id.const_mul_atTop' two_pos
  have h1 : s = 1 := by
    refine tendsto_nhds_unique (hs.comp h2k) ?_
    simp [Function.comp_def, heven]
  have h2 : s = 1 + 1 := by
    have h2k1 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp h2k
    refine tendsto_nhds_unique (hs.comp h2k1) ?_
    simp only [Function.comp_def, hodd]
    refine Tendsto.const_add 1 (hF0 ▸ ?_)
    have hcont : ContinuousAt F 0 :=
      (continuousOn_enorm_sq_div_bergmanKernel continuousOn_const).continuousAt
        (ball_mem_nhds 0 one_pos)
    exact hcont.tendsto.comp (htend.comp h2k1)
  rw [h1] at h2
  exact absurd h2 (by norm_num)

end MZPolynomials
