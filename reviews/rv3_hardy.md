# Review rv3: `HardyKernels`, `Reflection`, `TorusToHardy`, `NoHardySampling`, `Example`
Reviewed: the statements at commit 9779334 (the five files have no later change), documents H, I, J and README, Section 3 of the PDF (pp. 7611–7618), Theorem 1.2 and the remarks on `H²` of the introduction, E-10..E-15, C-07, S-05, S-06, and "PDF and TeX" for the whole paper. Notebook as in the working tree of 24 Dec, 13:15.

## Verdicts
| Module | Verdict |
|---|---|
| `HardyKernels` | true and faithful; one missing statement (3) |
| `Reflection` | true and faithful; unused hypotheses in `exists_reflected` (2) |
| `TorusToHardy` | true; the hypotheses of `theorem1_2` are too strong because of `n = 0` (1) |
| `NoHardySampling` | right |
| `Example` | true; four statements have unused hypotheses (2) |
| Documents H, I, J | complete, constants right; small additions (5–8) |
| E-10..E-15, C-07, S-05, S-06 | right; some errata are missing (9), TeX differences missing (10) |

No blockers. No false statement was found.

## Major
**1. `theorem1_2`: `hρ` and `hρ0`.** For `n = 0`, Lean has `γ/0 = 0`, so `hρ` says `1 ≤ ρ < 1` and forces `L 0 = 0` (checked in Lean). A family with a nonempty `Λ_0` cannot be used, although `Λ_0` plays no role. `hρ0` is an additional hypothesis that the paper does not have, and it is there only for `n < γ`. Proposed fix, in the style of `theorem3_2`:
```lean
    {ρ : ∀ n, Fin (L n) → ℝ}
    (hρ : ∀ n : ℕ, γ < n → ∀ k : Fin (L n), 1 - γ / n ≤ ρ n k ∧ ρ n k < 1) :
    (∀ n : ℕ, γ < n → (range fun k ↦ (ρ n k : ℂ) * Circle.exp (ν n k)) ⊆ annulus γ n) ∧
      IsMZHardy fun n ↦ range fun k ↦ (ρ n k : ℂ) * Circle.exp (ν n k)
```
and no `hρ0`: for `n > γ`, `ρ ≥ 1-γ/n > 0`. The proof should then use `exists_mz_of_torus` for `n > 4γ` and not `theorem3_2`: for small `n` the points may be `0`, and `IsMZTorus` asks for `circleProj '' Λ n ⊆ sphere 0 1` for all `n`.

**2. Unused hypotheses** (the implementers are told to stop on them, so they should go before the freeze).
- `exists_reflected`: `hn : 4 * γ < n` and `a ∈ wideAnnulus γ n` are not used by the proof of I.3. `p₁(μ) = q(a)` or `q(1/ā)` holds for every `a ∈ ℂ`, and the norm estimate for every `n` (for `n = 0` all is constant). Checked with 4000 random `p, a, n, γ` without the two hypotheses: `|p₁(μ)| ≤ |p(a)|`. Fix: remove `hn`; conclusion `∀ a : ℂ, ‖q.eval (movePoint γ n a)‖ ≤ ‖p.eval a‖`. (`hn` is needed in `movePoint_mem`, `lemma3_3`, `exists_limit_polynomial`.)
- `example_i`: `hγ`. The last point is not in the annulus for every real `γ` (checked in Lean), and `z^n - s^n` vanishes at the other points, `s = 1-γ/n`.
- `example_ii`: `hγ`. Only `s > 0` for large `n` is used.
- `example_weaklyConverges`: `hγ` and `hα`. `|s| → 1` for every real `γ`, and `α_n → 0` is enough.
- `example_iii`: `hα`. With `|α_n|` in place of `α_n` the proof J.7 is the same. Without it the statement contains the set `Λ'_n` of the paper (`α_n = 0`). `hγ` is used (Lemma 3.1).
- `hα`, `hα1` and `hγ` in `example_iii_iff` are used; `hα1` cannot be omitted, because for `α_n = 2` the family is a Marcinkiewicz–Zygmund family.

If the hypotheses of the paper are preferred for the reader, keep them only where the proof really uses them.

## Minor: statements
**3. `HardyKernels`: nothing says that (32) is the reproducing kernel of `H²`.** The Bergman side has `bergmanKernel_reproducing`. Proposed, exact and easy from the Taylor series:
```lean
theorem circleAverage_mul_conj_hardyKernel {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {w : ℂ} (hw : ‖w‖ < 1) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Real.circleAverage (fun z ↦ f z * conj (hardyKernel z w)) 0 r = f (r ^ 2 * w)
```
(`= ∑ a_k r^{2k} w^k`); `r → 1` gives `f(w)`. Not used by later modules.

**4. Smaller points.**
- `IsMZTorus`: `∀ n, Λ n ⊆ sphere 0 1` also restricts the small `n` in `theorem3_2` (`0 ∉ Λ_n` for `n ≤ γ`), while `hΛ` and `hinj` do not. Optional: put this condition under `n ≥ n₀`.
- `example_iii_printed_false`: `∀ᶠ n, α n < 1 - γ/n` can be `∀ n, γ < n → α n < 1 - γ/n`, nearer to the paper. Take `α_n = 1-2γ/n` for `n > 2γ`, `(1-γ/n)/2` for `γ < n ≤ 2γ`, and `1/2` for `n ≤ γ`.
- The last remark of the paper on the weak limit in `ℂ` (`{0} ∪ ∂𝔻`) is not in Lean; `WeaklyConverges` is only about the disc. The header of `Example` says "the last remarks": say that this one is omitted, or add it.
- (28) for a general `f ∈ H²` (boundary values) is not formalized; the docstring of `hardySq` says it honestly. Enough.

## Minor: proof documents
**5. I.5.** The recursion for `p_ℓ` needs no dependent choice: define only `m_ℓ` by recursion, prove by induction on `ℓ` that there is `q` with `deg q ≤ n`, the two norm estimates and `|q(m_ℓ(a))| ≤ |p(a)|` for all `a ∈ A_{γ/n}`, and then `choose`.

**6. I.6.** (a) The first toolkit theorem is for points of type `Circle`: say how `circleProj (x k)` is lifted (`x_k ≠ 0` because `γ/n < 1/2`). (b) It is applied with `B n` in place of `B`, and gives at most `C₁B` points. (c) The estimate `≤ 2|x_k-x_l|/min(…)·…≤ 8/n` has dots; write: `|x̃-ỹ| ≤ 2|x-y|/max(|x|,|y|)`, `|x-y| < 2/n`, `|x| ≥ 1/2`, so `≤ 8/n`. Then `|t| ≤ 4π/n`, an arc of length `8π/n < 26/n`, `N = 26` in `ncard_arc_le_mul`. (`ncard_arc_le_mul` has the strict condition `L < N L'` and open arcs: enlarge a little.)

**7. J.6–J.8.** Checked by hand and numerically. In J.8 (⇐) say that one may take `a ≥ 0`. `K_n(β) ≥ ∑_{k≤m} a^{2k} ≥ m` has `m+1` terms, so it is right for `a` near `1`.

**8. Library names.** All the names quoted in H, I, J exist, with the signatures that the documents assume: `Polynomial.sum_sq_norm_coeff_eq_circleAverage` (the sum is over `p.support`), `Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C`, `tendsto_subseq_of_bounded`, `ENNReal.tendsto_tsum_compl_atTop_zero`, `IsPrimitiveRoot.geom_sum_eq_zero`, `Complex.isPrimitiveRoot_exp`, and the four of the toolkit. The toolkit also has `monotoneOn_circleAverage_norm_rpow` (monotone means), useful for H.2.

## Notebook
E-10 to E-15, C-07, S-05 and S-06 are right against the PDF. E-11: `p = z^n` contradicts the printed inequality. E-14: right; the construction needs `γ/n ≤ 1/4` exactly.

**9. Errata of the PDF that are missing.** Mathematical:
- **p. 7598 (the "bulk" of the Hardy space).** The text says that the bulk is where `k(z,z)` and `k_n(z,z)` are comparable, and that for `H²` it is `C_{γ/n}`. In `C_{γ/n}` one has `k_n(z,z) ≍ n` and `k(z,z) = 1/(1-|z|²) → ∞` at the circle: they are not comparable. They are comparable in `B_{1-γ/n}`. The reason given at the end of the sentence (the norm only sees the boundary) is the right one.
- **p. 7613.** "There can be no analogue of Theorem 2.11" should be Theorem 2.12 (or 1.1 (ii), as on p. 7597): without sampling sets, the statement "sampling implies Marcinkiewicz–Zygmund" is empty, not false. P. 7618 cites 2.12.
- **p. 7618.** "Thomas proves that a set `Λ` is sampling for `H²` if and only if it is norming for `H^∞`": it should be *PT-sampling*; with the definition (2) there are no sampling sets.
- **p. 7609, Step 1.** `#(Λ ∩ B̄(w,0.5(1-|w|))) ≤ C` for all `w ∈ B_{1-γ/n}`: `Λ` does not depend on `n`, so it is for all `w ∈ 𝔻`.
- **p. 7609–7610.** The radius `r` "solely depends on these given constants", but `r = r(N)`.
- **p. 7610, `III_n`.** The factor `c_γ^{-1}` is lost in the second inequality.
- **p. 7615.** "Then by (30)": the dilation by `(1+γ/(3n))^{-1}` uses the inequality before (30).

Misprints:
- pp. 7605, 7611: "Lemma 2.7" is Proposition 2.7.
- p. 7605, proof of 2.7 (ii): `z ∈ B_{1-γ₀/n}`, and the sum is over `Λ_n ∩ B(z,…)`. Proof of 2.8: `B(z_j, 0.5(1-|z_j|))` is a Euclidean disc, with at most `C` points.
- p. 7604 (after (18)) and p. 7606: the sums over `λ ∈ C_{γ/n}` are over `Λ ∩ C_{γ/n}` and `Λ_n ∩ C_{γ/n}`.
- p. 7607, Remark: `|D(z,r)|` is `|D_n(z,r)|`.
- p. 7611, footnote 1: the sum is on the right-hand side of (27).
- p. 7596: "polynomials of degree `n`" means degree at most `n`.
- Language: p. 7597 "identical zero"; p. 7598 "the constants is"; p. 7616 "a sequence on polynomials"; p. 7618 "this not even covered".

(Three of these are also in `rv2`. The measure `∑ k(λ,λ)δ_λ` of p. 7603 and `|κ_n|` on p. 7602 are already in E-15.)

**10. "PDF and TeX".** The PDF pages and the TeX were read side by side for the whole paper, and the running text was compared by a script. The list in the notebook is right. Missing:
- Theorem 2.12, Step 3: the PDF has the multiplicities `m(λ)` in the sum over `Λ ∩ B_{1-γ/N}`; the TeX does not.
- Theorem 2.12, `III_n`: the PDF has `≤ c_γ^{-1}∑`, the TeX `= ∑`.
- Theorem 2.12, `II_n`: the PDF cites Lemma 2.6 and (18), the TeX only Lemma 2.6; (18) has no number in the TeX.
- Lemma 3.3, Step 1: the PDF has a new paragraph with the inequalities for `|μ|` when `n > 4γ`; the TeX has a shorter argument, which is not right for `2γ < n < 4γ`, since `(1+x/3)(1-x) ≥ 1-3x/4` only if `x ≤ 1/4`.
- "Some exponents in the proof of Proposition 2.7": in (ii) the TeX has `(1-|z|²)^{-1}` three times, the PDF `(1-|z|²)^{-2}` (right).

No other mathematical difference. The constant `1-e^{-4γ}` of the TeX in (34) is false, for instance `γ = 1/2`, `n = 50`.

## What was checked
- **Truth.** `n = 0`, `n ≤ γ`, `B ≤ 0`, `p = 0`, `a = 0`, empty and infinite `Λ`, repeated points, points outside the disc, `α_n` equal to `0` or negative. `IsMZTorus` cannot hold at `n = 0`, so `n₀ ≥ 1`: harmless.
- **Numerics.** (34) for seven values of `γ` in `[10⁻³, 40]` and `n < 160`: the lower bound is nearly sharp (ratio 1.006), the upper one has a factor of at least 4.9. (8) and the inclusion in `A_{3γ/(4n)}`: no failure. Example (best constants, `n = 10, 40, 120`): the lower one is stable for `α_n = 0`, `1/n²`, `-1/n`, `0.9` (`γ = 1`: 0.088, 0.088, 0.088, 0.016) and tends to `0` for `1-2γ/n` and `1-n^{-1/2}`, as `example_iii_iff` says.
- **By hand.** All the constants of H, I and J; `(2/3)∑γ_j = 8γ/3`.
- **Faithfulness.** Lemma 3.1, Lemma 3.3 (i)–(iii), Theorems 3.2 and 1.2 agree with the PDF, with explicit constants. The set `t` in `lemma3_3` does not depend on `p`, as in the paper. The injectivity in `theorem1_2` is the condition that the points `e^{iν}` are different; it is needed.
- **Interfaces.** Imports agree with README. There are no duplicates.
- **Not checked.** The proofs quoted from Thomas, Duren–Schuster and [22]; the section number of Lemma 16 in [4].
