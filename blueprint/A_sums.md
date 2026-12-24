# A. `Defs`, `SampleSum`
`sampleSum K Λ f = ∑' a : Λ, ‖f a‖ₑ² / ‖K a a‖ₑ` in `ℝ≥0∞`. The kernels have positive diagonal, so `‖K a a‖ = K(a,a)`.
- `sampleSum_mono`: `tsum` over a subtype as `tsum` of an indicator, or `ENNReal.tsum_mono_subtype`.
- `sampleSum_congr`: `tsum_congr`.
- `sampleSum_le_mul_of_kernel_le`: termwise, then `ENNReal.tsum_mul_left`. If `‖K' a a‖ = 0` then `‖K a a‖ = 0`, and both quotients are `0/0 = 0` or `∞` (and `ofReal c⁻¹ * ∞ = ∞`, `c⁻¹ > 0`). Otherwise `1/‖K'‖ ≤ c⁻¹/‖K‖`, also if `‖K‖ = 0` (right side `∞` or numerator `0`).
- `sampleSum_union_le`, `sampleSum_iUnion_le`: `ENNReal.tsum_union_le`, `ENNReal.tsum_iUnion_le` (`tsum_iUnion_le` over a fintype).
- `sampleSum_add_le`: `(x+y)² ≤ 2x²+2y²` in `ℝ≥0∞` (`ENNReal.add_pow_le…` or `inner_le_nnorm…`; from `ℝ≥0`), `ENNReal.div_add_div_same`, `ENNReal.tsum_add`, `tsum_mul_left`.
- `mul_encard_le_sampleSum`: `ENNReal.tsum_const`-type lemma: `∑' _ : Λ, c = c * Λ.encard` (`ENNReal.tsum_set_const`), monotonicity.
- `sampleSum_coe_finset`: `Finset.tsum_subtype`, `ENNReal.ofReal_sum_of_nonneg`, `ofReal_div_of_pos`, `ofReal_norm_eq_enorm`.

## Implementation notes (A)
- `enorm_add_sq_le` (`‖x + y‖ₑ² ≤ 2‖x‖ₑ² + 2‖y‖ₑ²`) is a public helper of `SampleSum`; `BergmanNorm`
  imports it (non-public import) for `bergmanSq_add_le`.
- Quality pass: no changes. `BergmanKernels` imports `SampleSum` publicly only for the files after
  it (`Separation` gets the lemmas in this way).
