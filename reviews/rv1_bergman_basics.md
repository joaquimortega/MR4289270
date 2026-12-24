# Review rv1: Bergman basics (`Defs`, `SampleSum`, `BergmanNorm`, `BergmanKernels`, `Separation`, `SamplingSubset`)

Commit 9779334. Read: the six modules; `blueprint/{README,A_sums,B_norm,C_kernels,D_separation}.md`; the PDF, pp. 7595–7618, as images; the TeX; `NOTEBOOK.md` E-01..E-04, E-15, C-*, S-01. For the interfaces also `UpperMZ`, `WeakLimits`, `SamplingToMZ`, `MZToSampling`, `CarlesonSequences`, `BergmanMetric` and the documents E, G.

## Verdicts
| Module | Statements | Proof document |
|---|---|---|
| `Defs` | accepted | – |
| `SampleSum` | accepted | A: accepted |
| `BergmanNorm` | accepted (minor 5) | B: accepted (minor 6) |
| `BergmanKernels` | all true; revise the presentation of Lemma 2.3 (i) (major 1, 2), minor 4 | C: accepted, with an addition for major 1 |
| `Separation` | accepted | D: accepted (minor 7) |
| `SamplingSubset` | accepted | D: accepted |
| Errata E-01..E-04, S-01, C-* | E-01 is partly wrong (major 1); the rest is right (minor 3, 8, 9) | |

No false statement was found in the six modules. No blocker.

## Major
1. **E-01, `lemma2_3_i`: the printed lower constant `1/4` is right; only `9/4` is wrong.** E-01, the docstring of `lemma2_3_i` and `fixed/corrections.py` (line 8) say that both constants are wrong, and `1/4` is replaced by `1/5`.
   The paper only claims that some `γ₀` exists. With `γ₀ = 4` the argument of the paper gives `1/4`: in (15), with `N = n+1`, `|w| ≤ 1-4/N`, `1-|w|² ≤ 8/N`, `|w|^N ≤ e⁻⁴`, the term is at most `12e⁻⁴ + e⁻⁴ = 13e⁻⁴ < 0.2382`. So the numerator is in `[0.7618, 1.2382]`, and
   `|κ_n| ≥ (4/9)·0.7618/(1-|w|²) > 0.338/(1-|w|²) ≥ 1/(4(1-|w|²))`, and `|κ_n| ≤ 4·1.2382/(√c₄ (1-|w|²)) < 4.97/(1-|w|²)`, `c₄ = 1-9e⁻⁸ > 0.996`.
   For `γ₀ = 3` the numerics (`n` up to 10⁴, `w ≥ 0`, the whole disc of `z`) give `0.445 ≤ (1-|w|²)|κ_n| ≤ 3.92`, so `1/4` seems to be true there too; `1/5` is only what the rough bound `10e⁻³ < 1/2` gives (`(4/9)·0.502 = 0.223`).
   *Fix.* (a) Add the corrected lemma that keeps the printed constant (this elaborates):
   ```lean
   /-- **Lemma 2.3 (i)**, corrected: `γ₀ = 4`, with the printed lower constant `1/4`, and with `5` in place of the
   printed `9/4`, which is not right for any `γ₀`, see `lemma2_3_i_printed_false`. -/
   theorem lemma2_3_i {n : ℕ} (hn : 1 ≤ n) {w z : ℂ} (hw : w ∈ bulk 4 n)
       (hz : z ∈ ball w ((1 - ‖w‖ ^ 2) / 2)) :
       1 / (4 * (1 - ‖w‖ ^ 2)) ≤ ‖normKernelN n z w‖ ∧
         ‖normKernelN n z w‖ ≤ 5 / (1 - ‖w‖ ^ 2) := by
   ```
   and keep the present statement for `bulk 3` with `1/5`, `7` under another name (`lemma2_3_i_three`), because Proposition 2.7 (ii) of the paper has `γ₀ ≈ 3` and `UpperMZ` (`proposition2_7_ii`, `theorem2_9_necessity`) uses `bulk 3`; change the reference in `E_upper.md`, item 2. To avoid two proofs, prove a private lemma: if the term in (15) is at most `η < 1`, the numerator is in `[1-η, 1+η]`; use `η = 10e⁻³` and `η = 13e⁻⁴`.
   (b) E-01: "The constant `9/4` is not right, whatever `γ₀` is: … The lower constant `1/4` is right if `γ₀ ≥ 4`." The same in the Summary and in `fixed/corrections.py`. If only one version is wanted, at least correct the claim about `1/4` in the three places.
2. **`lemma2_3_i_printed_false` does not say which constant is wrong.** It refutes the conjunction, and the docstring says "false with the printed constant `9/4`". *Fix*: refute the upper bound alone; it is stronger, has the same proof (item 10 of C), and gives the present statement in one line (checked in Lean):
   ```lean
   theorem lemma2_3_i_upper_printed_false :
       ¬ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ n : ℕ, 1 ≤ n → ∀ w ∈ bulk γ₀ n, ∀ z ∈ ball w ((1 - ‖w‖ ^ 2) / 2),
         ‖normKernelN n z w‖ ≤ 9 / (4 * (1 - ‖w‖ ^ 2)) := by
   ```
   Keep the present one as a corollary.

## Minor
3. **Missing errata in E-15.**
   - p. 7603, after Proposition 2.4: the measure must be `∑ k(λ,λ)⁻¹ δ_λ`, not `∑ k(λ,λ) δ_λ`. It is corrected in `fixed/corrections.py` with the tag E-15, but it is not in the notebook.
   - p. 7601, third line of the formula for `q(1-γ/n)`: the expansion also has the term `-γ⁴/n⁴` (with `x = γ/n` the factor is `1+2γ-5γx+(4γ-4)x²+(4-γ)x³-x⁴`). Harmless.
   - p. 7602, Lemma 2.3 (ii), proof: `κ_n(z) ≥ …` should be `|κ_n(z,w)| ≥ …`.
4. **`norm_bergmanKernel_self`: `hz` is not needed.** The equality holds for all `z` (for `|z| = 1` both sides are `1/0 = 0`); proved in Lean without `hz`. *Fix*: `theorem norm_bergmanKernel_self (z : ℂ) : ‖bergmanKernel z z‖ = 1 / (1 - ‖z‖ ^ 2) ^ 2`. Otherwise an implementer meets an unused hypothesis in a frozen statement.
5. **`corollary2_1_small`: `1 ≤ n` is not needed** (`annulus γ 0 = ∅`, checked in Lean). *Fix*: remove it and treat `n = 0` first, or keep it on purpose; the uses have `n ≥ 1`. In the same way `0 < γ` in `corollary2_1` is not needed (for `γ ≤ 0` the annulus is empty); I would keep it, as in the paper. In `corollary2_1_const`, `2 * γ < n` can be `2 * γ ≤ n`, as in the proof in the paper.
6. **B, item 2, and D, items 6 and 9: measurability.** `setLIntegral_ball_eq_lintegral_circleMap` asks `Measurable f`, and `tsum_setLIntegral_le_of_encard_le` asks `Measurable F`, on all of `ℂ`; here `f` is only controlled in the disc. *Add*: "apply it to the indicator of the disc times `‖f‖ₑ²`, measurable since `f` is continuous on the open disc". In D, item 6, `lintegral_iUnion` for the disjoint discs needs only measurable sets.
7. **D, item 2 (⇒)**: "WLOG `δ' ≤ 1`" must be "WLOG `δ' < 1`" (for instance `δ' ≤ 1/2`), since `ball_subset_hypDisc` has the hypothesis `ρ < 1`.
8. **E-04.** The printed definition says "disjoint in `𝔻`" and the proof of Lemma 2.6 says `B_λ ⊆ 𝔻`, so the authors may mean that the discs are contained in `𝔻`, which gives `δ ≤ 1`. *Fix*: say it, and call it an implicit assumption that should be stated. The mathematical content of E-04 is right (`Λ = {0}`, `f = 1`, `γ/n ≥ 1`: `1 ≤ 4/δ²` is false for `δ > 2`).
9. **"PDF and TeX".** Add: Lemma 2.2 (ii), proof, has `n ≥ 3` in the TeX and `n ≥ 4` in the PDF (right: `10 > 9` for `n = 3`); the `#` in Proposition 2.4 (iii) is missing in the TeX; the sentence before the estimate after (15) has the condition `γ ≥ 1`, `n ≥ 1` only in the PDF.

## What was checked
**`Defs`** (also for the later modules).
- `γ/0 = 0` makes `bulk γ 0` the disc and `annulus γ 0` empty; `γ > n` gives an empty bulk. `wideAnnulus` is `{0}` for `γ = n` and empty for `γ > n > 0`; Section 3 uses large `n`.
- `sampleSum`: the kernels are at least `1` or nonzero on the diagonal in the disc, so `x/0` does not occur. `IsMZTorus`: the weight `1/n` is junk only for `n = 0`, and `n₀` can be increased.
- `IsCarlesonSeq` is (22) for `n ≥ 1` (C-06). `bergmanDisc` is the disc of the length metric `√kₙ |dz|`, with curves in the disc; it is empty for `r ≤ 0`.
- `WeaklyConverges`: the sets are bounded and contain `∂B ≠ ∅` (`0 < r`), so the junk value `0` of `hausdorffDist` does not occur. `WeaklyConvergesFor` is the same with a general `d`.
- `hardySq` is right for holomorphic functions, and it avoids E-12. `exampleSet` is (43). `stolzAngle` is the set of the paper, empty for `a ≤ 0`; the maximal function in `IsPTSampling` is lower semicontinuous, so the lower integral is the integral.

**`SampleSum`**: all cases with `‖K a a‖ = 0` and infinite sums are right.

**Numerics** (`scratch/rv1_num.py`, `scratch/rv1_num2.py`).
- (8) and the constant of Corollary 2.1: no violation, `γ ∈ [10⁻³, 60]`, `n < 300`.
- Lemma 2.2 (i) with `c_γ` for all `n ≥ max(γ,1)` (S-01): least ratio 1.000. The algebra of C, item 7, is right. Lemma 2.2 (ii), lower bound for all `n > γ`: least ratio 2.01; upper bound right for `n ≥ 4`.
- Lemma 2.3 (i): see 1. Counterexample of item 10: `17.10 > 11.84`. Lemma 2.3 (ii) with `ε = min(1, e^{-4γ}/48)`, `K = max(3, 4e^{2γ})`: no violation on a grid (`γ ≤ 5`, `n < 80`).
- (16), both inclusions, all `ρ < 1`: no violation in 10⁵ random points. The bounds `δ/(2+δ)`, `|a-b| < (1-|a|)/2` (item 4) and `d ≤ 1/2` (item 9): no violation.

**Proofs read line by line**: `lemma2_6_radius` for negative `r` and `r > 1`; `lemma2_6` for any `γ`, `n`; the constants `4/(πδ²)`, `4K/δ²`; Proposition 2.4, (i)⇒(iv), `(1-ρ²)²`; Lemma 2.5: the constants `M`, `M'`, `C` do not depend on `ε`, so there is no circularity. E-02 and E-03 agree with the PDF.

**Library names**: the `AnalysisToolkit` and `TauCeti` names in A–D exist and have the form that is used (the constant 256 in item 8 is the one of the library); the Mathlib names that I looked up exist, except the ones written with "…", which are hints. `exists_coloring_nat` is for relations on `ℕ`: an enumeration of `Λ` and `D = C-1` (`C ≥ 1`) are needed.

**Interfaces**: the uses in `UpperMZ`, `SamplingToMZ` and `MZToSampling` agree with the statements here; I did not find a missing statement or a duplicate. I did not review the proofs of those modules.

**Not checked**: no proof was formalized, except the small facts marked "checked in Lean"; numerics are evidence, not proofs.
