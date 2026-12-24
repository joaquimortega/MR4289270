# Formalization of Gröchenig, Ortega-Cerdà, *Marcinkiewicz–Zygmund inequalities for polynomials in Bergman and Hardy spaces* (J. Geom. Anal. 2021)

A Lean 4 / Mathlib formalization of

> K. Gröchenig, J. Ortega-Cerdà, *Marcinkiewicz–Zygmund inequalities for polynomials in Bergman and Hardy spaces*, J. Geom. Anal. 31 (2021), 7595–7619. MR4289270.

Page numbers are those of the journal. The formalization was directed by one of the authors.

A Marcinkiewicz–Zygmund family is a sequence of finite sets `Λₙ` such that the square of the norm of every polynomial `p` of degree at most `n` is comparable with the sampling sum `∑_{λ ∈ Λₙ} |p(λ)|² / kₙ(λ, λ)`, with constants that do not depend on `n`. Here `kₙ` is the reproducing kernel of the polynomials. In the Bergman space these families correspond to the sampling sets of the whole space. The Hardy space has no sampling sets, but it has Marcinkiewicz–Zygmund families: one can obtain them from those of the circle.

## What is proved

All the results of the paper, with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**. The names are in the namespace `MZPolynomials`.

| Paper | Lean | File |
|---|---|---|
| **Theorem 1.1** (Theorems 2.11 and 2.12): sampling sets of `A²(𝔻)` give Marcinkiewicz–Zygmund families, and weak limits of these families are sampling sets | `theorem1_1`, `theorem2_11`, `theorem2_12` | `MZToSampling.lean`, `SamplingToMZ.lean` |
| **Theorems 1.2 and 3.2**: families in `H²(𝔻)` from families in the circle | `theorem1_2`, `theorem3_2` | `TorusToHardy.lean` |
| (6), Corollary 2.1 | `bergmanSq_of_hasSum`, `corollary2_1`, `corollary2_1_const`, `corollary2_1_small` | `BergmanNorm.lean` |
| Lemmas 2.2 and 2.3 (2.3 (i) with a correct constant), reproducing kernels | `lemma2_2_i`, `lemma2_2_ii`, `lemma2_3_i`, `lemma2_3_ii`, `bergmanKernel_reproducing`, `bergmanKernelN_reproducing` | `BergmanKernels.lean` |
| Proposition 2.4, Lemma 2.6 | `proposition2_4`, `lemma2_6`, `lemma2_6_union` | `Separation.lean` |
| Lemma 2.5 (Seip) | `lemma2_5` | `SamplingSubset.lean` |
| Proposition 2.7, Corollary 2.8, **Theorem 2.9**: geometric description of the upper inequality | `proposition2_7_i`, `proposition2_7_ii`, `proposition2_7_ii_partition`, `proposition2_7_iii`, `corollary2_8`, `theorem2_9` | `UpperMZ.lean` |
| **Theorem 2.10** (its proof is omitted in the paper): Carleson sequences for polynomials | `theorem2_10`, `upperMZAt_iff_carleson` | `CarlesonSequences.lean` |
| Remark after Theorem 2.10: the first Bergman metric | `isCarlesonSeq_iff_bergmanDisc`, `upperMZ_iff_bergmanDisc` | `BergmanMetric.lean` |
| Weak limits; (25), corrected | `weaklyConverges_iff_dist`, `weaklyConverges_iff_pseudoDist`, `WeaklyConverges.le_liminf`, `WeaklyConverges.limsup_le`, `WeaklyConverges.tendsto_sampleSum` | `WeakLimits.lean` |
| Section 3.1, Lemma 3.1 | `hardySq_of_hasSum`, `hardyKernelN_reproducing`, `circleAverage_mul_conj_hardyKernel`, `lemma3_1`, `lemma3_1_sum` | `HardyKernels.lean` |
| Lemma 3.3 | `lemma3_3` | `Reflection.lean` |
| There are no sampling sets for `H²(𝔻)` (Thomas; Duren, Schuster) | `not_isSamplingHardy` | `NoHardySampling.lean` |
| The example at the end; (iii) with the exact condition `limsup αₙ < 1` | `example_i`, `example_ii`, `example_iii`, `example_iii_iff`, `example_weaklyConverges`, `not_isPTSampling_singleton` | `Example.lean` |

Four statements of the paper are not true as they are printed, and this is proved too: `lemma2_3_i_upper_printed_false`, `tendsto_sampleSum_printed_false`, `eq25_printed_false`, `example_iii_printed_false`.

Not formalized: the `A^p` version mentioned after Theorem 2.12, the density theorem of Seip, the theorem of Thomas on PT-sampling sets and the boundary values of the functions of `H²(𝔻)`, which the paper only recalls; and the last remark on the weak limit of the example in `ℂ`.

## Statements

- The definitions are in [`MZPolynomials/Defs.lean`](MZPolynomials/Defs.lean) and use only Mathlib.
- Squares of norms and sampling sums have values in `[0, ∞]`, so a finite upper bound contains the convergence of the sum.
- `𝒫ₙ` is the set of the polynomials `p` with `p.natDegree ≤ n`.
- The norm of `H²(𝔻)` is the supremum of the means over the circles of radius `r < 1`. The definition of the paper with boundary values is not enough (`NOTEBOOK.md`, E-12).
- `IsMZBergman`, `IsMZHardy` and `IsMZTorus` ask for the inequalities for `n ≥ n₀`, as in the paper.

[`NOTEBOOK.md`](NOTEBOOK.md) lists the errors of the paper. The main theorems are correct. The statements that needed a correction are Lemma 2.3 (i), formula (25) and part (iii) of the last example; the proofs of Theorems 2.9 and 2.11 have small gaps, which are repaired. Some implicit conditions are made explicit (`δ ≤ 1` in Lemma 2.6, `n ≥ n₀` in Corollary 2.8 and Theorem 2.9), and the definition of `H²(𝔻)` and the sentence on sampling in `H²(𝔻)` in the introduction are corrected. The proof of Corollary 2.8 needs other radii.

**Differences in the proofs.** The proofs follow the paper. The changes, with their reasons, are in `NOTEBOOK.md`.

## Repository

| Path | Content |
|---|---|
| `MZPolynomials/` | the formalization |
| `MZPolynomialsChallenge.lean`, `MZPolynomialsSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design and proof documents |
| `reviews/` | independent reviews of the definitions, statements and proof documents |
| `NOTEBOOK.md` | errors, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- [comparator](https://github.com/leanprover/comparator) checks the @NTHM@ main theorems. `MZPolynomialsChallenge.lean` states them with Mathlib only. See [`comparator/README.md`](comparator/README.md) and the log `comparator/last_run.log`.
- `lake build` gives no warning (Mathlib standard linter set) and `#lint` finds nothing. See [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).
- The axioms of all the theorems are `propext`, `Classical.choice` and `Quot.sound`.
- `MZPolynomials/` has @NFILES@ files and about @NLINES@ lines.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, AnalysisToolkit `v0.3.0` (a private library of one of the authors; Mathlib and Tau Ceti come through it). Because of this library the project can be built only with access to it; `MZPolynomialsChallenge.lean` needs only Mathlib.

```sh
lake exe cache get
lake build MZPolynomials
```
