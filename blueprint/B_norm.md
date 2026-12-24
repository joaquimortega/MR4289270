# B. `BergmanNorm` (Section 2.1)
1. **(8)**. Lower: `x = γ/n ∈ [0,1/2]`. `1 - x ≥ e^{-2x}`: the function `log(1-x)+2x` is concave, `0` at `0` and `1 - log 2 > 0` at `1/2`; or: `e^{-2x}` is convex, below its chord on `[0,1/2]`, which is `1 - 2(1-e^{-1})x ≤ 1 - x` as `2(1-e^{-1}) ≥ 1`. Power `n`. For `n = 0`, `γ = 0`. Upper: `0 ≤ 1-x ≤ e^{-x}` (`Real.one_sub_le_exp_neg`), power `n`; `n = 0` gives `γ ≤ 0`.
2. **`setLIntegral_ball_of_hasSum`**. Polar coordinates (`AnalysisToolkit.setLIntegral_ball_eq_lintegral_circleMap`): `∫_{B_R}|f|² = ∫_0^R r (∫_0^{2π} |f(re^{iθ})|² dθ) dr` (it asks a function that is measurable on `ℂ`: apply it to the indicator of the open disc times `‖f‖ₑ²`). For `0 ≤ r < R` the series converges absolutely and uniformly on `|z| = r`, and Parseval gives `∫_0^{2π}|f(re^{iθ})|²dθ = 2π ∑|a_k|² r^{2k}`
   (the family `a_k r^k` is absolutely summable: compare `ContractiveBergman/OneVar.lean` of `../MR3885157`, private lemmas `summable_norm_mul_pow_of_hasSum`, `hasSum_sq_norm_tsum_fourier`, `circMean_two_eq_tsum`; copy them with a provenance line). Then Tonelli (`lintegral_tsum`) and `∫_0^R 2π r^{2k+1} dr = π R^{2k+2}/(k+1)`.
3. (6): `R = 1`; `bergmanSq` divides by `π`. Polynomials: `a_k = p.coeff k`, finite sum (`hasSum_sum_of_ne_finset_zero`, `Polynomial.eval_eq_sum_range`), all `R`. `memBergman_eval`: finite sum `< ∞`.
4. **(7)**: `ρ^{2k+2} ≥ ρ^{2n+2}` for `k ≤ n`, `ρ ≤ 1`, termwise. For `ρ ≥ 1` the opposite inequality: `setLIntegral_ball_le_pow_mul_bergmanSq`.
5. **Corollary 2.1**: `𝔻` is the disjoint union of `B_{1-γ/n}` and `C_{γ/n}` (`γ > 0`, `γ ≤ n`, so `n ≥ 1`), so `∫_C = ∫_𝔻 - ∫_B ≤ (1 - ρ^{2n+2})‖p‖²` with (7), `ρ = 1-γ/n ∈ [0,1)`; do the subtraction with real numbers (all is finite), or `ENNReal.le_sub…`. Constant: `ρ^{2n+2} = (ρ^n)² ρ² ≥ e^{-4γ}/4` as `ρ ≥ 1/2`.
   Small `γ`: `ρ^{2n+2} ≥ 1 - (2n+2)γ/n ≥ 1 - 4γ` (Bernoulli, `one_add_mul_le_pow`), `n ≥ 1`; for `n = 0` the annulus is empty (`γ/0 = 0`); `γ₀ = min 1 (ε/4)`.
6. `bergmanSq_add_le`: `‖f+g‖² ≤ 2‖f‖²+2‖g‖²` pointwise; `lintegral_add_left'` with `f` a.e. measurable on `𝔻` (continuous on an open set).
7. **Density**: `f` has a Taylor series `∑ a_k z^k` in `𝔻` (`DifferentiableOn.hasFPowerSeriesOnBall` or `Complex.hasSum_taylorSeries_on_ball`). `f - ∑_{k<N}` has the coefficients `a_k`, `k ≥ N`; by (6) its norm is the tail of a finite sum `∑' |a_k|²/(k+1)`, which tends to `0` (`ENNReal.tendsto_tsum_compl_atTop_zero` or `tendsto_sum_nat_add`).

## Implementation notes (B)
- There is one Parseval identity on circles, `hasSum_sq_norm_circleAverage` (a power series in a
  disc, mean over a smaller circle), also used for `H²`. It is proved from the identity for
  polynomials (`Polynomial.sum_sq_norm_coeff_eq_circleAverage`) applied to the partial sums, and
  dominated convergence, not through Fourier series on `AddCircle`.
- For a disc of radius `R`, the absolute summability of `a_k r^k`, `r < R`
  (`summable_norm_mul_pow_of_hasSum`) comes from `FormalMultilinearSeries.le_radius_of_tendsto` at
  some `s ∈ (r, R)`, and the continuity of `f` from `continuousOn_tsum`. The function given to the
  polar formula is `‖f‖ₑ²` on the disc and `0` outside.
- (8), upper bound: it is `Real.one_sub_div_pow_le_exp_neg` of Mathlib (the lemma `pow_le_exp_neg`
  is gone). Lower bound: `-x/(1-x) ≤ log (1-x)` and `x ≤ 1/2`.
- New public helpers: `exp_neg_four_mul_le_pow`, `hasSum_coeff_mul_pow`,
  `summable_norm_mul_pow_of_hasSum`, `hasSum_sq_norm_circleAverage`, `bergmanSq_eval_of_le`.
