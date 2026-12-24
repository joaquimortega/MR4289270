# G. `SamplingToMZ`, `WeakLimits`, `MZToSampling` (Sections 2.4, 2.5)
## Theorem 2.11
The paper applies Lemma 2.6 to `Λ`, which need not be separated. The argument is right for the set `Λ'` of Lemma 2.5, and this is what we do.
`Λ' ⊆ Λ` uniformly discrete and sampling with constants `A',B'`; `δ ∈ (0,1]` its separation. `γ₀` is half of the constant of `corollary2_1_small` for `ε = A'δ²/8`, applied to `(1+δ)γ ≤ 2γ`; this replaces (24). Let `n₀=1`, `p ∈ 𝒫ₙ`, `Λ_n=Λ∩B_{1-γ/n}`, `Λ'_n=Λ'∩B_{1-γ/n}`.
`Λ'∖Λ'_n = Λ'∩C_{γ/n}`; Lemma 2.6 and Corollary 2.1: `∑_{Λ'∩C_{γ/n}}|p|²/k ≤ (4/(πδ²))∫_{C_{(1+δ)γ/n}}|p|² ≤ (A'/2)‖p‖²`. So `∑_{Λ'_n}|p|²/k ≥ (A'/2)‖p‖²` (finite quantities; `A'‖p‖² ≤ x + (A'/2)‖p‖²` gives it). `K_n ≤ k`: `∑_{Λ_n}|p|²/K_n ≥ ∑_{Λ'_n}|p|²/k`.
Upper bound: Lemma 2.2 (i), `K_n ≥ c_γk` on `B_{1-γ/n}`: `∑_{Λ_n}|p|²/K_n ≤ c_γ^{-1}B‖p‖²`. Finite: `f=1` in the sampling inequality gives `∑_Λ(1-|λ|²)² < ∞`, and the terms are bounded below on `B_{1-γ/n}` (`n ≥ 1`).

## Weak limits
1. **`weaklyConverges_iff`.** (⇒) `r<1`, `r' = (1+max(r,0))/2`, `B=B̄(0,r')`, `ε'=min(ε,r'-max(r,0))`. For large `n` the Hausdorff distance is `<ε'` (`Metric.exists_dist_lt_of_hausdorffDist_lt`; the sets are bounded and nonempty since `∂B ≠ ∅`, so the `edist` is finite). A point of `Λ_n∩B̄(0,r)` is at distance `≥ r'-r ≥ ε'` from `∂B`, so the near point is in `L∩B`. The same in the other direction. (⇐) `B=B̄(c,s) ⊆ 𝔻`; compactness gives `B ⊆ B̄(0,r)`, `r<1`. Let `a ∈ Λ_n∩B`, `b ∈ L`, `|a-b|<ε`. If `b ∈ B`, good. If not, the segment `[a,b]` meets `∂B` at distance `<ε` from `a`. The same for the points of `L`. So the Hausdorff distance is `≤ ε` (`hausdorffDist_le_of_mem_dist`).
2. **Other distances.** `weaklyConverges_iff_dist`: `<ε` and `≤ε` versions, as in 1. `pseudoDist`: on `B ⊆ B̄(0,r)`, `r<1`: `|x-y|/2 ≤ d(x,y) ≤ |x-y|/(1-r²)`.
3. **Counting.** If `L∩B(w,r)` had `C+1` points, take disjoint discs around them in `B(w,r)`; for large `n` each contains a point of `Λ_n`; contradiction with the bound for infinitely many `n`. (`r ≤ 0`: empty.) The paper has the closed disc `B̄(w,r)` for `L`: false in general (points of `Λ_n` outside may converge to points of the circle).
4. **`le_liminf`.** `∑'` is the supremum of the finite sums. For a finite `F₀ ⊆ L∩U` take disjoint discs in `U`; for every `t < ∑_{F₀}F`, by continuity, for large `n` there are different points of `Λ_n∩U` with sum `> t`.
5. **`limsup_le`.** `L∩S = {b_1,…,b_m}`. For `η>0` let `ε_j` be such that `F ≤ F(b_j)+η` on `B(b_j,ε_j)` (in `S`) and `#(Λ_n∩B(b_j,ε_j)) ≤ K` for large `n`. The rest `S' = S∖⋃B(b_j,ε_j)` is compact and does not meet `L`; as `L` is locally finite in `𝔻`, `S'` has a positive distance to `L`, so `Λ_n∩S'=∅` for large `n` (1). So the sum is at most `∑_jK(F(b_j)+η)` for large `n`; `η→0`. Without the condition on `L` it is false (`L` accumulating at a point of `S` that is not in `L`).
6. **`tendsto_sampleSum`.** `F=|f|²(1-|z|²)²`, continuous. `L` has the same bounds: for `b ∈ 𝔻` a small disc has at most one point of `Λ_n` for each `n` (δ-separation: two points `a,a'` with `|a-b|,|a'-b|<ε` have `|a-a'| ≥ δ(1-|a|)+δ(1-|a'|)`, impossible for small `ε`), so by 3 at most one point of `L`; hence `L` is locally finite in `𝔻`. (5) with `K=1`, `S=B̄(c,r)`, and (4) with `U=B(c,r)`; `L∩B̄(c,r)=L∩B(c,r)`.
7. **Counterexamples.** `Λ_n={1/2+1/(n+4)}`, `L={1/2}`: the sums in `B̄(0,1/2)` are `0`, and the limit has `(3/4)²`. For (25): `Λ_n={0}` if `n` is even, `{0,1/(n+3)}` if `n` is odd, `L={0}`: the sums are `1` and `1+(1-(n+3)^{-2})² → 2`. Weak convergence by 1.

## Theorem 2.12
Write `n_j=φ(j)`, `Λ_n` with constants `A,B` for `n ≥ n₀`.
**Step 1.** `γ=3`. Proposition 2.7: `C` with `#(Λ_n∩B(w,(1-|w|)/2)) ≤ C` for `w ∈ B_{1-3/n}`, a partition of `Λ_n∩B_{1-3/n}` in `C` sets with separation `δ=1/5`, and `#(Λ_n∩C_{3/n}) ≤ C₁n`. Every `w ∈ 𝔻` is in `B_{1-3/n}` for large `n`. By 3, `#(L∩B(w,(1-|w|)/2)) ≤ C` for all `w ∈ 𝔻`; so `L` is a union of `C` sets with separation `1/5` and it is locally finite in `𝔻`. In particular (Bessel, module D) `∑_L|f|²/k ≤ B_L‖f‖²` for all `f ∈ A²`: this is the upper sampling inequality.
**Step 2.** `p` a polynomial, `N` its degree. Let `ε₀ = A c₃ δ²/(8C)` (`C ≥ 1`, `c₃ = 1-7e^{-6}`) and `r<1` with `(1/π)∫_{|z|≥r-δ(1-r)}|p|² ≤ ε₀‖p‖²`: `corollary2_1_small` with `ε₀` and degree `M=max N 1` gives `γ'`; take `r=1-γ'/((1+δ)M)`, so that `r-δ(1-r)=1-γ'/M`. (`C` can be `0`: use `C+1` everywhere.) For `n=n_j` large (`n ≥ N`, `n ≥ n₀`, `r<1-3/n`), `A‖p‖² ≤ I_n+II_n+III_n`.
`I_n = ∑_{Λ_n, |λ|<r}|p|²/K_n ≤ c₃^{-1}∑_{Λ_n∩B̄(0,r)}|p|²/k`, and by 5 with `S=B̄(0,r)`, `K=C` (in small discs), `limsup I_n ≤ c₃^{-1}C∑_{L∩B̄(0,r)}|p|²/k`.
`II_n = ∑_{r≤|λ|<1-3/n} ≤ c₃^{-1}(4C/(πδ²))∫_{|z|≥r-δ(1-r)}|p|² ≤ (A/2)‖p‖²` (Lemma 2.6 for the union).
`III_n = ∑_{Λ_n∩C_{3/n}}|p|²/K_n ≤ ‖p‖_∞²·C₁n/(c n²) → 0` (Lemma 2.2 (ii), `n>3`).
So `(A/2)‖p‖² ≤ c₃^{-1}C∑_L|p|²/k`, (27), with a constant that does not depend on `p`.
**Density.** Let `A₁=4C/(Ac₃)`, so `2‖p‖² ≤ A₁∑_L|p|²/k`. For `f ∈ A²` and `η>0` take `p` with `‖f-p‖² < η`. `‖f‖² ≤ 2‖p‖²+2η ≤ A₁∑_L|p|²/k+2η ≤ 2A₁∑_L|f|²/k + 2A₁B_Lη+2η`; `η→0`.
**Step 3** of the paper proves the upper bound by weak convergence and Lemma 2.6; the paper says that it also follows from the geometric description, and that is what Step 1 does.
**Theorem 1.1** is 2.11 and 2.12 with `φ=id`.

## Implementation notes
The proofs follow the text above. Differences:
* `weaklyConverges_iff_dist` is proved directly from the Hausdorff distance, not through 1; the two
  proofs share `tendsto_hausdorffDist_zero`.
* In 2.12, `C` is the sum of the constants of Proposition 2.7 (ii) (count and partition) plus one;
  the partition is completed with empty sets (`exists_eventually_card_le_and_partition`). In the
  radius `r`, `γ' = min γ₁ 1`, so that `r ≥ 0`.
* The sum `I_n` is `limsup_sampleSum_disc_le`; the limit `j → ∞` uses
  `limsup (u + w) ≤ limsup u + limsup w`.
* Public lemmas of `WeakLimits` not named above: `WeaklyConverges.encard_inter_ball_le`,
  `finite_inter_closedBall_of_encard_le` and `continuousOn_enorm_sq_div_bergmanKernel`.
