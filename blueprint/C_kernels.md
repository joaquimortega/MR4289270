# C. `BergmanKernels` (Section 2.2)
Write `u = z w̄`, `K_n(z) = ∑_{k≤n}(k+1)|z|^{2k}`.
1. (9): induction on `n` for `(1-u)² ∑(k+1)u^k = 1+(n+1)u^{n+2}-(n+2)u^{n+1}` (`ring`). `norm_…_self`: `z z̄ = |z|²`, the sum is a nonnegative real. `≥ 1`: the term `k=0`. `≤ (n+1)(n+2)/2`: `|z| ≤ 1`, `∑(k+1)` (`Finset.sum_range_id_mul_two` or induction).
2. `K_n(z) ≤ k(z,z)` for `|z|<1`: with `r=|z|²`, `(1-r)²∑(k+1)r^k = 1 - ((n+2)r^{n+1}-(n+1)r^{n+2}) ≤ 1`, since `(n+2) - (n+1) r ≥ 0`. Convergence `k_n → k`: (9) and `n u^n → 0`, `|u|<1` (`tendsto_self_mul_const_pow_of_abs_lt_one`), or `hasSum_coe_mul_geometric…`.
3. Reproducing property of `k_n`: both sides are linear in `p`; the integrals of `z^j z̄^k` on `𝔻` are `π/(k+1)` if `j=k`, else `0` (polar coordinates, `AnalysisToolkit.setIntegral_ball_eq_intervalIntegral_circleAverage`). For `f ∈ A²`: take polynomials `p_N → f` in `A²` (module B). `k(·,w)` is bounded on `𝔻` for `|w|<1`, so the right side is continuous for the norm of `A²`;
   the left side is continuous too, by the submean property (`AnalysisToolkit.ofReal_pi_mul_sq_mul_norm_sq_le_setLIntegral_ball` in a disc around `w`). For a polynomial, `∫ p conj k_n → ∫ p conj k` since `k_n(·,w) → k(·,w)` uniformly on `𝔻` (`|u| ≤ |w| < 1`). Any other direct proof is fine too.
4. Normalized kernel: `k_n(·,w) = ∑ (k+1) w̄^k z^k` has the norm `∑ (k+1)²|w|^{2k}/(k+1) = K_n(w)` by `bergmanSq_of_hasSum` or `bergmanSq_eval`; `K_n(w) ≥ 1`. For the full kernel: `1/(1-z w̄)² = ∑(k+1)w̄^k z^k`, norm `∑(k+1)|w|^{2k} = (1-|w|²)^{-2}`, times `(1-|w|²)²`.
5. `enorm_eval_sq_le`: Cauchy–Schwarz for `p(w) = ∑ (a_k/√(k+1)) (√(k+1) w^k)`; valid for all `w ∈ ℂ` (`Finset.sum_mul_sq_le_sq_mul_sq`).
6. **`c_γ > 0`**: `1+2γ < e^{2γ}` (`Real.add_one_lt_exp`).
7. **Lemma 2.2 (i)**. `K_n = k(z,z)(1 - q(r))`, `r=|z|`, `q(r) = (n+2)r^{2n+2} - (n+1)r^{2n+4}`, (13). `q` is increasing on `[0,1]`: `q'(r) = 2(n+1)(n+2)r^{2n+1}(1-r²) ≥ 0`. With `x=γ/n ∈ (0,1]`, `r ≤ 1-x`:
   `q(1-x) = (1-x)^{2n}·(1-x)²(n+2-(n+1)(1-x)²)`. The paper expands the second factor and uses `n ≥ n_γ`. In fact it is `≤ 1+2γ` for all `n ≥ γ`: it equals `(1-x)²(1 + (n+1)(2x-x²)) = (1-x)²(1+2x-x²) + (1-x)²(2γ-γx)`; the first term is `s(2-s) ≤ 1` with `s=(1-x)²`, the second is `≤ 2γ`.
   And `(1-x)^{2n} ≤ e^{-2γ}` by (8). So `1-q ≥ c_γ`.
8. **Lemma 2.2 (ii)**. Upper: `(n+1)(n+2)/2 ≤ n²` for `n ≥ 4`. Lower for `n ≥ 2γ`: the terms with `k ≥ n/2` are at least `n/2` in number (`#{k : n ≤ 2k, k ≤ n} ≥ (n+1)/2`), each at least `(n/2)(1-γ/n)^{2n} ≥ (n/2)e^{-4γ}` by (8). For `γ < n < 2γ` (missing in the paper): `e^{-4γ}n²/4 < γ²e^{-4γ} < 1 ≤ K_n`, as `γ < e^{2γ}`.
9. **Lemma 2.3 (i)**, `γ₀ = 3`. Let `s = 1-|w|²`, `|z-w| < s/2`. (14): `s/2 ≤ |1-z w̄| ≤ 3s/2`. Also `|z| < 1`: `|w|+(1-|w|²)/2 ≤ 1`. Numerator of (9): `|(n+2)u^{n+1}-(n+1)u^{n+2}| < 1/2`. With `N=n+1`: it is `N|u^N((N+1)/N - u)| ≤ N|w|^N(|1-u|+1/N) ≤ (3/2)N|w|^N(1-|w|²) + |w|^N`, (15).
   `t ↦ t^N(1-t²)` is increasing on `[0,√(N/(N+2))]`, and `|w| ≤ 1-3/n ≤ 1-3/N ≤ √(N/(N+2))`. At `t=1-3/N`: `1-t² ≤ 6/N`, `t^N ≤ e^{-3}`, total `≤ 9e^{-3}+e^{-3} = 10e^{-3} < 1/2` (`e³ > 20.08`: `Real.exp_one_gt_d9`).
   So `|k_n(z,w)| ∈ [ (1/2)(4/(9s²)), (3/2)(4/s²) ] = [2/(9s²), 6/s²]`. `√K_n(w) ∈ [√c₃/s, 1/s]`, `c₃ = 1-7e^{-6} > 0.98` (Lemma 2.2). So `|κ_n| ≥ 2/(9s) ≥ 1/(5s)` and `|κ_n| ≤ 6/(√c₃ s) ≤ 7/s`. (If `n ≤ 3` then `B_{1-3/n}` is empty.) This is `lemma2_3_i_three`.
   `lemma2_3_i` is the same with `γ₀=4`: at `t=1-4/N`, `1-t² ≤ 8/N`, total `≤ 13e^{-4} < 0.2382`; numerator in `[0.7618, 1.2382]`; `|κ_n| ≥ (4/9)·0.7618/s ≥ 1/(4s)`, `|κ_n| ≤ 4·1.2382/(√c₄ s) ≤ 5/s`, `c₄ = 1-9e^{-8} > 0.99`.
   Use one private lemma for both: if (15) is at most `η < 1`, the numerator of (9) is in `[1-η, 1+η]`; so `(4/9)(1-η)/s² ≤ |k_n(z,w)| ≤ 4(1+η)/s²`.
10. **Printed constant false**: fix `w = 9/10`, `z = 199/200·…`: any `z` real with `0 < z-w < s/2 = 0.095`, e.g. `z = 0.994`. For `n` large `w ∈ B_{1-γ₀/n}`. `κ_n(z,w) → (1-w²)/(1-zw)² = 0.19/(0.1054)² > 17` while `9/(4·0.19) < 11.9`: contradiction in the limit. This is `lemma2_3_i_upper_printed_false`; `lemma2_3_i_printed_false` follows from it.
11. **Lemma 2.3 (ii)**. `n > γ > 0`, `w ∈ C_{γ/n}`, `ε ≤ 1`. For `|ζ-w| < ε/n`: `|ζ| ≤ 1+1/n`, so `|ζ w̄|^k ≤ (1+1/n)^n ≤ e ≤ 3` for `k ≤ n`. `|∂_ζ k_n(ζ,w)| ≤ ∑_{k=1}^n k(k+1)|ζw̄|^{k-1} ≤ 3n·n(n+1) ≤ 6n³`; mean value inequality on the convex disc: `|k_n(z,w)-K_n(w)| ≤ 6n³ε/n = 6εn²`. `√K_n(w) ≥ e^{-2γ}n/2` (Lemma 2.2 (ii)) and `K_n(w) ≤ (n+1)(n+2)/2 ≤ 3n²`.
    So `|κ_n(z,w)| ≥ √K_n(w) - 6εn²/√K_n(w) ≥ e^{-2γ}n/2 - 12εe^{2γ}n ≥ e^{-2γ}n/4` if `ε = min(1, e^{-4γ}/48)`, and `|κ_n| ≤ √3 n + 12εe^{2γ}n ≤ 3n`. `K = max(3, 4e^{2γ})`.

## Implementation notes (C)
- Item 3: for polynomials the passage `kₙ → k` is by dominated convergence, not uniform
  convergence.
- Item 9: `lemma2_2_ii_lower` (all `n > γ`) is proved first and gives the lower bound of
  `lemma2_2_ii`.
- Item 11: `|zᵏ - wᵏ|` is estimated by the factorization of `zᵏ - wᵏ`, not by the mean value
  inequality. The last step is the real-variable lemma `div_sqrt_bounds`.
