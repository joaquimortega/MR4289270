# J. `NoHardySampling`, `Example`
## No sampling sets for `H²`
1. `exists_blaschke`: `f = ∏_{a∈s}(z-a)/(1-āz)`, holomorphic near the closed disc, `|f|=1` on the circle, `|f| ≤ 1` in `𝔻`. `hardySq f = 1`: `≤ 1` from the bound; `≥ 1`: the means over `|z|=r` tend to `1` as `r→1` by uniform continuity on the closed disc.
2. **Theorem.** Suppose `Λ` is sampling, constants `A,B`. `f=1`: `∑_Λ(1-|λ|²) ≤ B < ∞` (Blaschke condition; `1/k(λ,λ)=1-|λ|²`). For `η>0` there is a finite `s ⊆ Λ` with `∑_{Λ∖s}(1-|λ|²)<η` (`ENNReal.tendsto_tsum_compl_atTop_zero`). `f` from 1 for `s`: `A ≤ ∑_Λ|f|²(1-|λ|²) ≤ ∑_{Λ∖s}(1-|λ|²) < η`. With `η=A`, contradiction.
   The paper (after Duren–Schuster) uses the infinite Blaschke product with the zeros `Λ`; the finite products avoid its convergence. This is only a technical change.

## The example
`ω_k=e^{2πik/n}`, `s=1-γ/n`, `β_n=α_ne^{2πi/n²}`, `K_n(z)=∑_{k≤n}|z|^{2k}`.
3. `inv_mul_sum_norm_eval_sq_roots_of_unity`: orthogonality of the characters (`IsPrimitiveRoot.geom_sum_eq_zero`, `Complex.isPrimitiveRoot_exp`), `(1/n)∑_kω_k^{i-j}=δ_{ij}` for `0≤i,j<n`; Parseval (module H).
4. **(i)** For large `n`, `β_n ∉ C_{γ/n}`, so the set has at most `n` points; `p=∏(z-sω_k)`, degree `n`, monic, `‖p‖² ≥ 1`, vanishes on the set: the sum is `0`.
5. **(ii)** `p=z^n-1`, `‖p‖²=2`. The projections are `ω_k` (`s>0`) and `e^{2πi/n²}` (`α_n>0`); `|p(e^{2πi/n²})|=|e^{2πi/n}-1| ≤ 2π/n`. So the sum is `≤ 4π²/n³ → 0`, contradiction with `2A`.
6. **Upper bound for the family** (any `0<α_n<1`): `(1/n)∑_k|p(sω_k)|²`: `p(sω_k)` is the value at `ω_k` of the polynomial of degree `<n` with the coefficients `a_0+a_ns^n, a_1s,…,a_{n-1}s^{n-1}`; so it is `≤ 2‖p‖²`. `K_n(sω_k) ≥ c n` (Lemma 3.1). `|p(β)|²/K_n(β) ≤ ‖p‖²`.
7. **(iii), `α_n→0`, proof of the paper.** `p=p(0)+z p̃`, `‖p‖²=|p(0)|²+‖p̃‖²`. `q(z)=p̃(sz)`, degree `<n`: `‖p̃‖² ≤ e^{4γ}‖q‖²` (30), `‖q‖²=(1/n)∑|p̃(sω_k)|²=(1/(ns²))∑|p(sω_k)-p(0)|² ≤ (8/n)∑(|p(sω_k)|²+|p(0)|²)` (`s ≥ 1/2`). With Lemma 3.1, `‖p‖² ≤ C(∑_k|p(sω_k)|²/K_n+|p(0)|²)`, `C` depending on `γ` (the last line of the paper omits the factor `e^{4γ}`).
   Perturbation: `|p(β)-p(0)| ≤ ‖p‖(∑_{k≥1}|β|^{2k})^{1/2} ≤ 2α_n‖p‖` for `|α_n| ≤ 1/2` (`α_n` may be `0` or negative: use `|α_n|`). So `|p(0)|² ≤ 2|p(β)|²+8α_n²‖p‖²`, and for large `n` `8Cα_n² ≤ 1/2`. `K_n(β) ≤ 1/(1-α_n²) ≤ 2`.
8. **The exact condition.** (⇐) `α_n ≤ a<1` for large `n` (then `a>0`). `p=c z^n+…`; `p=r+c(z^n-s^n)`, `deg r<n`, so `r(sω_k)=p(sω_k)`. `S=(1/n)∑|p(sω_k)|²=‖r(s·)‖² ≥ e^{-4γ}‖r‖²`. `|r(β)|² ≤ ‖r‖²/(1-a²)`. `|β^n-s^n| ≥ s^n-a^n ≥ e^{-2γ}-a^n ≥ e^{-2γ}/2` for large `n`. So `|c| ≤ 2e^{2γ}(|p(β)|+|r(β)|)`, `‖p‖² ≤ 2‖r‖²+2·2|c|²`, all controlled by `S+|p(β)|²`; `K_n(β) ≤ 1/(1-a²)`; Lemma 3.1.
   (⇒) If for every `a<1` there are arbitrarily large `n` with `α_n>a`: `p=z^n-s^n`, `‖p‖² ≥ 1`, `p(sω_k)=0`, `|p(β)| ≤ 2`, `K_n(β)=∑_{k≤n}α_n^{2k}`; for fixed `m`, `K_n(β) ≥ ∑_{k≤m}a^{2k} ≥ m` with `a` close to `1` and `n ≥ m`. So `A ≤ 4/m` for all `m`, contradiction.
   Printed (iii) false: `α_n = 1-2γ/n` for `n>2γ`, `(1-γ/n)/2` for `γ<n≤2γ`, `1/2` for `n≤γ`; it is in `(0,1)`, less than `1-γ/n` for `n>γ`, and tends to `1`. In (⇐) one may take `a ≥ 0`.
9. **Weak limit.** `weaklyConverges_iff`: `|sω_k|=1-γ/n>r` for large `n`, `|β_n| → 0`; and `0` is near `β_n`.
10. **`{0}` is not PT-sampling**: `f(z)=z`, norm `1`, `M_{{0}}f=0`.

## Implementation notes (`NoHardySampling`)
* As in the document: finite Blaschke products replace the infinite product of the paper.
* The product is `TauCeti.blaschkeProduct`. That its norm in `H²` is `1` is the private lemma
  `hardySq_eq_one_of_norm_eq_one` (continuity on the closed disc is enough).

## Implementation notes (`Example`)
* `sum_roots_of_unity` is now `inv_mul_sum_norm_eval_sq_roots_of_unity`. The orthogonality of 3 is
  proved with the geometric sum.
* Parseval's identity for polynomials, the projections on the circle and `kₙ(z, z) ≠ 0` come from
  `Reflection`, which `Example` imports.
* In 8 (⇐) the bound `‖p‖² ≤ 2‖r‖² + 3|c|²` is used (`normSqH_le_of_leading`).
* In 8 (⇒) the bound for the term at `β_n` is `8/m`, so `A ≤ 8/m`.
