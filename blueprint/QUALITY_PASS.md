# Quality pass

All the modules of `MZPolynomials/` went through the Tau Ceti quality filters. `Defs.lean` is unchanged. `scripts/check_statements.py scaffold-reviewed .` lists these public changes: `L ⊆ ball 0 1` is added to the conclusions of `tendsto_sampleSum_printed_false` and `eq25_printed_false` (final review, finding 12); an unused condition is dropped in `exists_bergmanDisc_subset`; `pow_le_exp_neg` is replaced by a lemma of Mathlib; `sum_roots_of_unity` has another name. `scripts/lbuild MZPolynomials` gives no warning and `#lint in MZPolynomials` passes.

## Q1. Library lemmas in place of our own
* `pow_le_exp_neg`: `Real.one_sub_div_pow_le_exp_neg` (Mathlib).
* The private lemmas on Blaschke products: `TauCeti.blaschkeProduct` and its lemmas.
* `exists_lt_one_subset_closedBall`: `exists_lt_subset_ball` (Mathlib).

Left: `hasSum_coeff_mul_pow` is `Polynomial.hasSum_eval` of Tau Ceti, but that module is not compiled in the common store; the proof is short. For the other general lemmas nothing was found by name; `exact?` was tried on 19 of them: 13 gave nothing and 6 did not finish, which does not show that they are absent.

## Q2. Lemmas proved twice
One public copy with a docstring:
* `BergmanNorm`: `hasSum_sq_norm_circleAverage` (Parseval on a circle, for power series; now the only proof of it), `summable_norm_mul_pow_of_hasSum`, `exp_neg_four_mul_le_pow`.
* `BergmanKernels`: `norm_bergmanKernelN_self_pos`. `HardyKernels`: `circleAverage_norm_eval_sq_of_natDegree_le`, `hardyKernelN_self_ne_zero`, `norm_hardyKernelN_self_le`.
* `Separation`: `inter_bulk_union_inter_annulus`, `pseudoDist_comm`, `IsDeltaSeparated.countable`, `pi_mul_sq_mul_enorm_sq_le_setLIntegral_ball` (submean value inequality), `setLIntegral_ball_one_add_inv_le` (integral over `B(0, 1+1/n)`), `exists_subset_encard_le_cover_ball` (points of a disc covered by small discs).
* `Reflection`: the lemmas on `circleProj` and on `wideAnnulus`.

Left: testing with normalized kernels is done once for sets of points (`UpperMZ`) and once for measures (`CarlesonSequences`), with other constants and hypotheses.

## Q3. Hypotheses, unused lemmas, imports
The linters report no unused argument. Unused imports are removed in `BergmanKernels`, `BergmanMetric`, `CarlesonSequences` and `Example`.

## Q4. Long declarations
The long proofs are split into private lemmas that state a step of the paper. The longest declaration has 82 lines.

## Q5. Names and docstrings
Module docstrings say what is proved and how, with the numbers of `NOTEBOOK.md`. Every public declaration has a docstring.

## Q6. Blueprint
Every document has "Implementation notes" with the differences.

## Candidates for the library
| Name | File | Statement |
|---|---|---|
| `hasSum_sq_norm_circleAverage` | `BergmanNorm` | Parseval's identity for a power series on a circle inside the disc of convergence |
| `setLIntegral_ball_of_hasSum` | `BergmanNorm` | the integral of `\|f\|²` on a disc in terms of the Taylor coefficients |
| `setLIntegral_ball_le_pow_mul_bergmanSq` | `BergmanNorm` | `∫_{B(0,ρ)} \|p\|² ≤ ρ^{2n+2} ∫_𝔻 \|p\|²` for `ρ ≥ 1`, `deg p ≤ n` |
| `exists_separated_partition` | `Separation` | a set with bounded overlap of discs is a finite union of separated sets |
| `exists_subset_encard_le_cover_ball` | `Separation` | points of a disc covered by a bounded number of small discs centred at them |
| `lemma2_5` | `SamplingSubset` | every sampling set of `A²(𝔻)` contains a separated sampling set (Seip) |
| `exists_minimum_phase` | `Reflection` | reflection of the zeros of a polynomial in the circle |
| `WeaklyConverges` and its lemmas | `WeakLimits` | weak limits of sets, with the Hausdorff distance or with points |
| `not_isSamplingHardy` | `NoHardySampling` | `H²(𝔻)` has no sampling sets |
| `inv_mul_sum_norm_eval_sq_roots_of_unity` | `Example` | the norm of a polynomial by sampling at the roots of unity |
