# H. `HardyKernels` (Section 3.1)
1. `circleAverage_norm_eval_sq`: Parseval for polynomials (`Polynomial.sum_sq_norm_coeff_eq_circleAverage`, applied to `p(ρX)`, `Polynomial.comp (C ρ * X)` or `Polynomial.scaleRoots`-free direct computation), any real `ρ`.
2. `hardySq_of_hasSum`: for `0<r<1` the mean of `|f|²` on `|z|=r` is `∑|a_k|²r^{2k}` (the Parseval identity used in module B); the supremum over `r` is `∑|a_k|²` (monotone: `≤` clear; `≥`: finite sums, `r→1`). If the sum is infinite both sides are `∞`.
3. Polynomials: finite sum; `= circleAverage` on the unit circle by 1 with `ρ=1`. `memHardy_eval`.
4. (30): `∑|a_k|²ρ^{2k}` between `ρ^{2n}∑` and `∑`; `(1-γ/n)^{2n} ≥ e^{-4γ}` by (8).
5. (31): geometric sum. Reproducing property: `circleAverage` of `z^j z̄^k` is `δ_{jk}` (linearity). `k_n → k`: `u^{n+1} → 0`. Diagonal: as in module C. `norm_eval_sq_le_hardy`: Cauchy–Schwarz with 1.
6. **Lemma 3.1.** `x=γ/n ∈ (0,1/2)`, `K_n(z)=∑_{k≤n}|z|^{2k}` is increasing in `|z|`, so it is between its values at `1-x` and `(1-x)^{-1}`. `K_n(1-x) = (1-(1-x)^{2n+2})/(1-(1-x)²)`: denominator `x(2-x) ≤ 2γ/n`, numerator `≥ 1-(1-x)^{2n} ≥ 1-e^{-2γ}`. `K_n((1-x)^{-1}) = ((1-x)^{-2n}-(1-x)²)/(1-(1-x)²) ≤ e^{4γ}n/γ`, since the denominator is `x(2-x) ≥ x` and `(1-x)^{-2n} ≤ e^{4γ}`.
7. (35): termwise, `sampleSum`-type comparison; constants as in the statement (`c n ≤ K_n` gives `c/K_n ≤ 1/n`; `K_n ≤ Cn` gives `1/n ≤ C/K_n`).
