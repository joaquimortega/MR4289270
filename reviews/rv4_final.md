# Review rv4: final referee report (statements, notebook, corrected paper, READMEs)

Read: `MZPolynomialsChallenge.lean` (all definitions, 50 theorems); pp. 7596–7618 of the journal PDF (7596–7617 as images, 7618 as text); `NOTEBOOK.md`; `fixed/mz_bergman_hardy_fixed_red.tex` in full and its PDF, pp. 1–22, as images; `fixed/CHANGES.md`; both READMEs. I did not read the Lean proofs and did not run Lean; `comparator/last_run.log` ends with "Your solution is okay!".

## Verdicts

| Part | Verdict |
|---|---|
| `MZPolynomialsChallenge.lean` | **Accept.** No false, vacuous or weakened statement found. Two optional additions (11, 12). |
| `NOTEBOOK.md` | **Accept after small changes.** E-01…E-17 are errors or omissions of the print, and the corrections are right, except one page reference (8). One small gap of the paper is missing (1). |
| `fixed/…_red.pdf` | **Minor revision.** One incomplete step (1), one wrong constant and one inconsistency caused by the corrections (2, 3), one missing range of `n` (4), one erratum not carried over (5), and details (6, 7, 9, 10). No theorem is affected. |
| `README.md` | **Accept after 13** (one sentence is not true) and 14. |
| `comparator/README.md` | **Accept** (see 11). |

## Findings

### Major
1. **Fixed paper, Theorem 2.9, (ii) ⇒ (i), last paragraph (print p. 7606); also missing in E-05.** "By assumption (21) the sum in the integral is bounded." The sum at `z` is `#(Λ_n ∩ C_{γ/n} ∩ B(z,1/n))`, and (21) is only for centres `w ∈ C_{γ/n}`. Here `z` runs over `B(0,1+1/n)`, so it can be outside the disc or in the bulk. The print has the same gap for `z ∈ C_{(γ+1)/n} ∖ C_{γ/n}`; the correction E-05 enlarges it. The claim is true with a larger constant.
   *Fix, fixed paper*: "By assumption (21) the sum in the integral is bounded: if it is not zero at `z`, then `z ∈ B(λ_0,1/n)` for some `λ_0 ∈ Λ_n ∩ C_{γ/n}`, and all the points that contribute are in `C_{γ/n} ∩ B(λ_0,2/n)`, which is covered by a bounded number of disks `B(w,1/n)` with `w ∈ C_{γ/n}`."
   *Fix, end of E-05*: "Also, (21) is only for centres in `C_{γ/n}`, and the sum of the characteristic functions is needed at all `z ∈ ⋃ B(λ,1/n)`; the points that contribute at `z` are in `C_{γ/n} ∩ B(λ_0,2/n)` for one of them, `λ_0`, and this set is covered by a bounded number of discs of (21)."

### Minor: mathematics of the corrected paper
2. **Corollary 2.8, proof: a factor `π` is lost by the correction E-07.** The area is now `≤ πn/γ`, but the text still says "at most `cn/γ` disks (where `c⁻¹` is the hyperbolic area of `Δ(z_j,1/10)`)". With this `c` the bound is `cπn/γ`. (In the print the area was `n/γ`, so `cn/γ` was consistent.) The centres must also be in the bulk for "They are contained in `B_{1-γ/(2n)}`".
   *Fix*: "we need at most `cπ n/γ` disks", and "with hyperbolic disks `Δ(z_j,1/5) ⊆ B(z_j,0.5(1-|z_j|))`, `z_j ∈ B_{1-γ/n}`, such that …".
3. **Proposition 2.7 (ii): "`γ_0 ≈ 3`" no longer agrees with Lemma 2.3 (i).** The corrected proof of the lemma has `γ ≥ 4`, and Proposition 2.7 (ii) takes its `γ_0` from there. (The value 3 is right, but with the constants `1/5` and `7`, `lemma2_3_i_three`, which the corrected paper does not mention.)
   *Fix*: replace "(`γ_0 ≈ 3`)" by "(`γ_0 = 4`)". Or keep it and add at the end of the proof of Lemma 2.3 (i): "With `γ ≥ 3` the same argument gives the constants `1/5` and `7`, which are enough for the applications."
4. **Lemma 2.3 (i), new text: the range of `n` is missing.** The lemma has no condition on `n`, but "`c_γ(1-|w|²)⁻² ≤ k_n(w,w)`" comes from Lemma 2.2 (i), stated only for `n ≥ n_γ`. It holds for all `n`, and a short reason is enough (checked also with random `n`, `γ`).
   *Fix*: after "with `c_γ ≥ 0.99` for `γ ≥ 4`" add "(this is (11), and here it holds for all `n`: with `N=n+1` and `|w| ≤ 1-γ/N` one has `q(|w|) = |w|^{2N}(1+N(1-|w|²)) ≤ e^{-2γ}(1+2γ)`)". The same line is a simpler proof of S-01.
5. **Erratum of E-15 not carried over: index sets.** E-15 says that some sums over `λ ∈ C_{γ/n}` are over `Λ ∩ C_{γ/n}` or `Λ_n ∩ C_{γ/n}`. The corrected paper still has `λ ∈ C_{γ/n}` in the proof of Lemma 2.6 (the two sums and the unions `⋃ B_λ`) and in the proof of Theorem 2.9 (first display on `C_{γ/n}`, the union, and the last sum). In the proof of Proposition 2.7 (ii) the sum over `λ ∈ B(z,0.5(1-|z|))` must be over `Λ_n ∩ B(z,0.5(1-|z|))`; E-15 does not mention this one.
   *Fix*: write `Λ ∩ C_{γ/n}` (Lemma 2.6) and `Λ_n ∩ …` (the other two) in these places, with rows in `corrections.py`; in E-15 add "p. 7605, proof of Proposition 2.7 (ii): the sum is over `Λ_n ∩ B(z,0.5(1-|z|))`, and `z ∈ B_{1-γ_0/n}`".
6. **Proposition 2.7 (i), (iii): small degrees (C-01) are not in the corrected paper.** The proof uses (8) and (12), so `n > 2γ`, but the statement is for every `γ`, with constants that depend only on `γ` and `B`. For `n ≤ 2γ` the monomial `z^n` does not work, since `λ` can be near 0.
   *Fix*: at the start of the proof add "We may assume `n > 2γ`: for `n ≤ 2γ` the polynomial `p=1` gives `#Λ_n ≤ B(n+1)(n+2)/2`, which is bounded by a constant that depends only on `γ` and `B`."
7. **Example (iii): "The same is true if `limsup α_n < 1`" has no reason**, and the perturbation argument before it only covers `α_n → 0`.
   *Fix*: add "(write `p = r + c(z^n-(1-γ/n)^n)` with `deg r < n`: the points on the circle control `‖r‖`, and then the last point controls `c`)".

### Minor: notebook and wording
8. **E-13, page reference.** Only p. 7597 has the wrong sentence. On p. 7613 the paper says that there are no sampling sequences and gives a correct argument (Blaschke sequences). *Fix*: "**E-13 (p. 7597).**", and at the end "On p. 7613 the statement and the argument are right."
9. **`fixed/`: small wording.**
   - Before Theorem 2.12, "Since the multiplicities are bounded": the multiplicities are no longer introduced. *Fix*: "Since these numbers are bounded, …".
   - Theorem 2.11, `γ ∈ (0,1/4]`: for `δ=1`, `n=1`, `γ=1/4` one has `n = 2(1+δ)γ`, and (8) is stated for `n > 2γ`. *Fix*: `γ ∈ (0,1/4)` and "observe that `n ≥ 1 > 2(1+δ)γ`" (as in E-06). The lower estimate in (8) also holds with equality, so nothing is wrong.
   - Introduction, corrected sentence on Thomas: the constants are not quantified. *Fix*: "there are no set `Λ ⊆ 𝔻` and constants `A,B>0` such that … for all `f ∈ H²(𝔻)`".
   - End of Step 1 of Theorem 2.12: "and on the polynomial" → "and on the degree of the polynomial" (as in E-15; the text has `r = r(N)`).
   - Theorem 2.9, new text: "by the computation before (7)" is stated there for `ρ<1`. *Fix*: add "(which is valid for all `ρ>0`)".
10. **Places where the "print" of `fixed/base.tex` is not the journal** (not marked in red; no effect on the meaning). Theorem 2.9 (i): the journal has `‖p‖²_{A²}`, base `‖p‖²`. Theorem 2.12: "or **of** some subsequence". Example (iii), p. 7617: `‖p‖²_{H²} = |p(0)|² + ‖p̃‖²_{H²}`, base without the subscripts. *Fix*: correct `base.tex`. Apart from these and typographic details, a word-by-word comparison of the text of the two PDFs shows no difference, and I found no new misprint in the formulas.
    Four corrections with the tag E-15 are not in E-15. *Fix*, add to E-15: "Language: p. 7598 'the constants is'; p. 7614 'it is important the constants'; p. 7616 'a sequence on polynomials'; p. 7618 'and this not even covered'."

### Minor: Lean statements (optional)
11. **Corollary 2.1, second inequality** (`1-(1-γ/n)^{2n+2} ≤ 1-e^{-4γ}/4`) is proved (`corollary2_1_const`) and is in the table of the README, but it is not in the challenge file; and `comparator/README.md` says that only "the lemmas of the proofs" are left out. *Fix*: add `MZPolynomials.corollary2_1_const` to `comparator/challenge.json` (and `lemma2_3_i_three`, cited in E-01), or write in `comparator/README.md`: "Also not in the list: `corollary2_1_const`, the second inequality of Corollary 2.1, and `lemma2_3_i_three`."
12. **`tendsto_sampleSum_printed_false`, `eq25_printed_false`: `L ⊆ ball 0 1` is not in the conclusion**, although in the paper `Λ ⊆ 𝔻`. It does not matter, because only `L ∩ B` with `B ⊆ 𝔻` is used, so `L` can be replaced by `L ∩ 𝔻`; but a reader has to notice it. *Fix*: add `L ⊆ ball 0 1 ∧` after `(∀ n, Λ n ⊆ ball 0 1) ∧` in both.

### Minor: README
13. **`README.md`, second paragraph.** "it has Marcinkiewicz–Zygmund families, which come from those of the circle" is not true for all of them: the last example of the paper is a family in `H²` whose projection is not one in `L²(𝕋)`. Also the *square* of the norm is comparable with the sampling sum. *Fix*: "… such that the square of the norm of every polynomial …", and "The Hardy space has no sampling sets, but it has Marcinkiewicz–Zygmund families: one can obtain them from those of the circle."
14. **`README.md`, last paragraph of "Statements", and the Summary of `NOTEBOOK.md`.** The list of corrected statements is not complete: Lemma 2.6 needs `δ ≤ 1` (E-04), Corollary 2.8 and Theorem 2.9 (ii) are for `n ≥ n_0` (E-16), the definition of `H²` and the sentence on Thomas are changed (E-12, E-13), and the proof of Corollary 2.8 is repaired too (E-07). *Fix*, add in both: "Some implicit conditions are made explicit (`δ ≤ 1` in Lemma 2.6, `n ≥ n₀` in Corollary 2.8 and Theorem 2.9), and the definition of `H²(𝔻)` and the sentence on sampling in `H²(𝔻)` in the introduction are corrected. The proof of Corollary 2.8 needs other radii."
    `README.md` links to `blueprint/QUALITY_PASS.md`, which does not exist yet: it must be there at the end.

## What was checked
**Definitions.** `γ/0 = 0` makes `annulus γ 0` empty and `bulk γ 0` the disc; for `γ > n ≥ 1` the bulk is empty and the annulus is the disc; both conventions are harmless, because the families are for `n ≥ n₀` and the other statements have `n ≥ 1`, `γ ≤ n`, or hold also there. The kernels on the diagonal are not zero at the points that are used, also outside the disc for `hardyKernelN`, so no `x/0` in `sampleSum`. `ENNReal.ofReal B` with `B < 0` is `0` and gives only the empty set. `IsMZBergman`, `IsMZHardy`, `IsMZTorus`: `A`, `B` before `n₀`, `n` and `p`, finite sets for `n ≥ n₀`, as in (1). `IsMZTorus` asks `Λ n ⊆ 𝕋` for all `n`; in `theorem3_2` this only excludes `0 ∈ Λ n` for `n ≤ γ`, which (ii) of the paper also does. `hausdorffDist` is used for bounded sets that contain `∂B ≠ ∅`. `hardySq` is a supremum over `r < 1`, right for holomorphic functions. `bergmanDisc` is the disc of the length metric `√k_n |dz|`.

**Order of the quantifiers.** The constants depend only on `B` (Proposition 2.7 (ii), Corollary 2.8) or on `γ` and `B` (2.7 (i), (iii)), and hold for all sets and all `n ≥ 1`, which is stronger than the paper. In `lemma3_3` the set `t` does not depend on `p`. In `theorem2_11` all `γ ≤ γ₀` are allowed. `theorem2_12` includes subsequences, `theorem1_1` (ii) is for the whole sequence, as printed. `theorem3_2` and `theorem1_2` ask the geometric conditions only for `n > γ`.

**Statements "printed … is false".** `lemma2_3_i_upper_printed_false` refutes the upper bound for every `γ₀`; `tendsto_sampleSum_printed_false` has sets with at most one point, so they are uniformly separated; `eq25_printed_false` shows that no limit exists, also not `∞`, which is stronger than "no multiplicities"; `example_iii_printed_false` has `0 < α_n`, and `α_n < 1-γ/n` for `n > γ`. They refute what is printed.

**Corrected paper.** All the displayed estimates were recomputed, among them: the expansion of `q(1-γ/n)`; `13e⁻⁴ < 0.24`, `1/3`, `4.96`, `4.96/√0.99 < 5`; `ε`, `K` in Lemma 2.3 (ii); `Δ(z,1/5) ⊆ B(z,0.5(1-|z|))`, the inclusion in `B_{1-γ/(2n)}` and its area `≤ πn/γ`; the factor `e⁴`; (24) and the constants `A/2`; (25) with `liminf` and `limsup`; `II_n ≤ A/2 ‖p‖²`; Lemma 3.3 (`1-3x/4 ≤ (1+x/3)(1-x)` for `x ≤ 1/4`), (38) on the closed disc, `8γ/3`; the example. The corrections E-01…E-17 are in the text, except for finding 5. The changes are small and local.

**Numerics** (`scratch/rv4/num.py`): the bound for `q` for all `n ≥ γ` (no violation in 2·10⁵ random cases); `(1-|w|²)|κ_n(z,w)| ∈ [0.46, 3.39]` in the sample, `γ₀ = 4`, `n ≤ 80`; the area in Corollary 2.8; the best constants of the example for `α_n = 1/n²` and `0.9` stay away from 0 for `n = 20, 80, 200`, and for `1-2γ/n` the lower one decreases like `1/n`.

**Not checked**: the Lean proofs, the numbers and placeholders of the READMEs, and the citations of the literature inside the paper.
