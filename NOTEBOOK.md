# Notebook
Errors (E), clarifications (C) and possible simplifications (S) found in K. Gröchenig, J. Ortega-Cerdà, *Marcinkiewicz–Zygmund inequalities for polynomials in Bergman and Hardy spaces*, J. Geom. Anal. 31 (2021), 7595–7619. Pages and numbers are those of the journal.

**Summary.** The theorems are true. Lemma 2.3 (i), formula (25) and statement (iii) of the last example are not true as printed; corrected versions are proved, and the printed ones are disproved in Lean. The proofs of Theorems 2.9 and 2.11 have small gaps, which are repaired with the methods of the paper.

## Errors
- **E-01 (Lemma 2.3 (i), p. 7602).** The constants `1/4` and `9/4` are not right: for `w` near the circle and `z` real near `w + (1-|w|²)/2`, `|κ_n(z,w)|` is near `4/(1-|w|²)`. The proof gives `|1-z w̄|⁻² ∈ [4/9, 4](1-|w|²)⁻²`. With `γ₀ = 3`: `1/(5(1-|w|²)) ≤ |κ_n(z,w)| ≤ 7/(1-|w|²)`. Lean: `lemma2_3_i`, `lemma2_3_i_printed_false`. The later use only needs some constants.
- **E-02 (Lemma 2.3 (ii), proof, p. 7602).** The constants at the end are inverted: `ε ≤ e^{-2γ}/(4C)` and `K = 4e^{2γ}` (also at least the constant of the upper bound).
- **E-03 (Lemma 2.2 (ii), p. 7600–7601).** The statement is for `n > max(γ,3)`, but the proof of the lower bound uses `n ≥ 2γ`. For `γ < n < 2γ` it is true because `k_n(z,z) ≥ 1 > γ²e^{-4γ}`. Lean: `lemma2_2_ii`.
- **E-04 (Lemma 2.6 and the definition of `δ`-separated, p. 7603).** One needs `δ ≤ 1`: otherwise the discs `B(λ, δ(1-|λ|))` are not in `𝔻`, and a set with one point is `δ`-separated for every `δ`, so that the constant `4/(πδ²)` cannot be right for large `δ`.
- **E-05 (Theorem 2.9, proof, p. 7606).** The discs `B(λ, 1/n)`, `λ ∈ C_{γ/n}`, are not contained in the annulus `C_{(γ+1)/n}`, because they may leave the unit disc. They are in `B(0, 1+1/n)`, and `∫_{B(0,1+1/n)}|p|² ≤ (1+1/n)^{2n+2}∫_𝔻|p|² ≤ e⁴∫_𝔻|p|²` for `p ∈ 𝒫ₙ`, by the computation before (7). Lean: `setLIntegral_ball_le_pow_mul_bergmanSq`.
- **E-06 (Theorem 2.11, proof, p. 7608).** Lemma 2.6 is applied to `Λ ∩ C_{γ/n}`, but `Λ` need not be separated; only the subset `Λ'` of Lemma 2.5 is. The argument is right for `Λ'`, with its own lower constant `A'`, since the sums over `Λ_n` are at least the sums over `Λ' ∩ B_{1-γ/n}`. Also, (24) with the estimate that follows needs `n > 2(1+δ)γ`; this is true for all `n ≥ 1` if `γ ≤ 1/4`.
- **E-07 (Corollary 2.8, proof, p. 7605).** `Δ(z,1/3) ⊆ B(z, 0.5(1-|z|))` is not true: (16) gives `B(z, 0.5(1-|z|²))`, which is almost twice as large near the circle. With `1/5` and `1/10` in place of `1/3` and `1/6` the proof is right. The hyperbolic area of `B_{1-γ/n}` is at most `πn/γ`, not `n/γ`.
- **E-08 (Formula (25) and the formula before it, p. 7609).** Not true as printed. (a) If `Λ` has a point in `∂B`, the points of `Λ_n` near it can be outside `B`. (b) The multiplicities may depend on `n`: if `Λ_n = {0}` for even `n` and `{0, 1/n}` for odd `n`, the sums do not converge. One has: the sum over `Λ ∩ int B` is at most the lower limit, and the upper limit is at most `K` times the sum over `Λ ∩ B`. This is all that the proof of Theorem 2.12 needs. The formula for separated sets is true if `Λ ∩ ∂B = ∅`. Lean: `WeaklyConverges.le_liminf`, `.limsup_le`, `.tendsto_sampleSum`, `tendsto_sampleSum_printed_false`, `eq25_printed_false`.
- **E-09 (Theorem 2.12, Step 1, p. 7609).** The bound for the open discs `B(w, 0.5(1-|w|))` passes to the limit for the open discs, not for the closed discs `B̄(w, 0.5(1-|w|))`. The open discs are enough. Lean: `WeaklyConverges.encard_inter_ball_le`.
- **E-10 (Example, p. 7617–7618).** (iii) is not true for all `α_n` with `0 < α_n < 1-γ/n`. If `α_n → 1`, for instance `α_n = 1-2γ/n`, the polynomials `z^n-(1-γ/n)^n` show that `(Λ_n)` is not a Marcinkiewicz–Zygmund family. The proof is for `α_n = 1/n²` and works if `α_n → 0`. The exact condition is `limsup α_n < 1`. Lean: `example_iii`, `example_iii_iff`, `example_iii_printed_false`.
- **E-11 (Example, p. 7618, first formula).** `‖p‖² ≤ ‖q‖²+|p(0)|²` should be `‖p‖² = ‖p̃‖²+|p(0)|² ≤ e^{4γ}‖q‖²+|p(0)|²`.
- **E-12 (p. 7611).** `H²(𝔻)` is not the set of the analytic functions with boundary values in `L²(𝕋)`: `exp((1+z)/(1-z))` has boundary values of modulus 1 and it is not in `H²`. One has to ask that the means over `|z|=r` are bounded.
- **E-13 (p. 7597, p. 7613).** "A function `f` satisfying … must be identical zero": the inequalities have to hold for all `f ∈ H²`; for one function they do not imply anything (`Λ={0}`, `f=1`). The correct statement is that no set `Λ` is a sampling set for `H²(𝔻)`. Lean: `not_isSamplingHardy`.
- **E-14 (Lemma 3.3 and Theorem 3.2, proofs, p. 7615–7616).** `Λ_n^{(1)} ⊆ 𝔻` and `Λ_n^{(ℓ)} ⊆ 𝔻` are not true (if `|λ|=1`, then `|μ|>1`). It is not used: (38) is applied at the points `λ` or `1/λ̄` of the closed disc. (38) is needed for `|z| ≤ 1`.
- **E-15 (small misprints).** (31): the exponent in the sum is `k`. (18): the left side is at `λ`, not at `z`. (37) and the line before: the leading coefficient of `p` is missing. Theorem 1.2: `H²(𝔻)`, not `H²(𝕋)`. Theorem 2.12, proof: `‖p‖²` in the first line and in the estimate of `II_n`. p. 7609: Lemma 16 of [4] is in Section 2.11. (iii) of Proposition 2.7, proof: `k_n(λ,λ) ≍ n²`.

## Clarifications
- **C-01.** (8), Corollary 2.1 and Proposition 2.7 are for `n` large with respect to `γ`; the finitely many small degrees are treated with `p=1`, which gives `#Λ_n ≤ B(n+1)(n+2)/2`. The constants still depend only on `γ` and `B`.
- **C-02 (Theorem 2.9, (i) ⇒ (ii)).** (21) is for discs of radius `1/n`, and Proposition 2.7 (iii) for discs of radius `ε/n`. One covers `B(w,1/n)` by a bounded number of small discs, whose centres can be in `C_{(γ+1)/n}`.
- **C-03 (Proposition 2.7 (ii), proof).** The points `λ` need not be in the bulk; only `k_n(λ,λ) ≤ k(λ,λ)` is used.
- **C-04 (16).** The second inclusion holds for all `ρ<1`.
- **C-05 (Theorem 2.12).** The proof needs that the weak limit is locally finite in `𝔻`; this follows from Step 1.
- **C-06 (Theorem 2.10).** The proof, omitted in the paper, is in `blueprint/F_carleson.md`, with the natural scale `max(1/n, 1-|z|)`; it also gives the Remark on the first Bergman metric. The conditions are for `n ≥ 1`.
- **C-07 (Theorem 3.2).** Lemma 3.3 needs `n > 4γ`; the statement is about large `n`, so this is no restriction. In condition (i), `A_{γ/n}` has no meaning for `n=γ`.
- **C-08 (Lemma 2.5).** It is quoted from Seip; a short proof is in `blueprint/D_separation.md`.

## Simplifications (not used in the formalized proofs, unless it is said)
- **S-01 (Lemma 2.2 (i)).** It holds for all `n ≥ max(γ,1)`: `(1-x)²(n+2-(n+1)(1-x)²) ≤ 1+2γ` for `x=γ/n ≤ 1`. No `n_γ` is needed. (Used.)
- **S-02 (Corollary 2.8).** The sum of the upper inequalities for an orthonormal basis of `𝒫ₙ` gives at once `#Λ_n ≤ B dim 𝒫ₙ = B(n+1)`. Also in Lean: `encard_le_mul_of_upperMZAt`. It contains Proposition 2.7 (i).
- **S-03 (Theorem 2.11).** Lemma 2.5 can be avoided: by Proposition 2.4, `Λ` is a union of `K` separated sets, and the proof works with `Aδ²/(8K)` in (24).
- **S-04 (Theorem 2.12, Step 3).** For a finite subset of `Λ`, weak convergence gives directly the upper inequality for polynomials, without Lemma 2.6.
- **S-05 (no sampling sets for `H²`).** Finite Blaschke products are enough: with `f=B_F`, `F ⊆ Λ` finite, `A ≤ ∑_{Λ∖F}(1-|λ|²)`, which is as small as we want. (Used.)
- **S-06 (Example (iii)).** Write `p=r+c(z^n-s^n)`, `deg r<n`; this gives the exact condition of E-10.

## PDF and TeX
The PDF (journal) is the source. The TeX is arXiv:2005.14176v1. The mathematics is the same; the text extraction of the formulas explains the low similarity. Differences seen: Lemma 3.3 has `n>2γ` in the TeX and `n>4γ` in the PDF (right); (34) has `1-e^{-4γ}` in the TeX and `1-e^{-2γ}` in the PDF (right); in Step 2 of Theorem 2.12 the TeX has `|z|>r-δ` and the PDF `|z|>r-δ(1-r)` (right); some exponents in the proof of Proposition 2.7.

## How the formalized proofs compare with those of the paper
The proofs follow the paper. Changes: E-05, E-06, E-07, E-08 (repairs); S-01, S-05; Theorem 2.12, Step 3, uses the geometric description, as the paper suggests after the proof; the proofs that the paper quotes or omits (Proposition 2.4, Lemma 2.5, Theorem 2.10, the Remark) are ours or standard.
