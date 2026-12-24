# Review rv2: `UpperMZ`, `CarlesonSequences`, `BergmanMetric`, `SamplingToMZ`, `WeakLimits`, `MZToSampling`
Scope: the six modules (commit 9779334), `blueprint/{README,E_upper,F_carleson,G_bergman_main}.md`, errata E-05..E-09, C-01..C-08, S-02..S-04. Compared with pp. 7597 and 7603–7611 of the PDF.

## Verdicts
| Module | Verdict |
|---|---|
| `UpperMZ` | accept (all statements true and faithful; documentation points 5, 6) |
| `CarlesonSequences` | accept after finding 1 |
| `BergmanMetric` | statements accepted; **not provable as a module until finding 1 is fixed** |
| `SamplingToMZ` | accept |
| `WeakLimits` | accept after finding 2 (unused hypothesis) |
| `MZToSampling` | accept |

No false statement was found. No blocker. Two majors (1, 2), the rest is minor.

## Major
**1. `polyScale` (`CarlesonSequences`), used in `BergmanMetric`: the body is not exported.** The file has `public section`, not `@[expose] public section` as in `Defs`. In another `module` file `unfold polyScale` and `rw [polyScale]` fail (checked: `scratch/rv2/Scale.lean`; the same test with `bulk`, from `Defs`, works). `BergmanMetric` has no lemma from which `1/n ≤ ω`, `1-|z| ≤ ω` or `ω ≤ 1` follow, so items 5–9 of document F cannot be done there.
Fix: `@[expose] noncomputable def polyScale …`. (A public lemma `polyScale_eq : polyScale n z = max (1 / n) (1 - ‖z‖) := rfl` is an alternative; `import all` is not advisable.)

**2. `WeaklyConverges.limsup_le`: `hF1` is not needed, and `hF` is too strong.** `F a ≤ F b + η` near `b` is trivial if `F b = ∞`, so finiteness of `F` is never used; continuity is used only at points of `S`, along `S`. By `GUIDE_impl.md` an implementer would have to stop on this. The better statement is proved in Lean in `scratch/rv2/Limsup.lean` (about 90 lines; the only `sorry` is the one of `weaklyConverges_iff`; it follows item 5 of document G and can be used as the proof).
Fix: replace the last line of hypotheses by `{F : ℂ → ℝ≥0∞} (hF : ContinuousOn F S) :`. The other hypotheses are necessary.

## Minor: statements
**3. `WeaklyConverges.encard_inter_ball_le`.** `hr : closedBall w r ⊆ ball 0 1` can be `ball w r ⊆ ball 0 1`: the proof uses only finitely many points of the open disc and small discs around them. Optional.
**4. `proposition2_7_i`, `proposition2_7_iii`.** `hγ : 0 < γ` is not logically necessary (`C_{γ/n} = ∅` if `γ ≤ 0`), but it is the hypothesis of the paper and the written proof uses it (Lemma 2.3 (ii), (8)). No change. In `theorem2_9_sufficiency` `hγ` is necessary.

## Minor: proof documents
**5. E, item 7 (annulus).** `tsum_setLIntegral_le_of_encard_le` asks for `[Countable Γ]`. Add: `Λ ∩ C_{γ/n}` is finite, because `C_{γ/n}` is covered by finitely many `B(w,1/n)`, `w ∈ C_{γ/n}`, and (21) holds.
**6. E, item 4.** (a) The area of `B_ρ` needs `ρ = 1-3/(2n) ≥ 0`; say that `B_{1-3/n} = ∅` for `n ≤ 3`. (b) `hyperbolicArea_ball_zero` is private in the toolkit: use `hyperbolicArea_setOf_pseudoHyperbolicExpr_lt` with centre `0`. (c) `exists_subset_separated_cover` gives no finiteness: say that every finite subset has at most `66n` elements, so the set is finite.
**7. F, item 9 (⇒).** `μ(D_n(z,r))` is not necessary, and `D_n(z,r)` is not known to be measurable (`Measure.sum_apply` asks for it). Count in the larger set: `Λ ∩ D_n(z,r) ⊆ Λ ∩ B(z,c₀ω) ∩ 𝔻`, and apply item 2 to this one.
**8. F, header and item 1.** The arXiv TeX has, as comments after the Remark and in the proof of Theorem 2.9, a sketch of the authors' proof of Theorem 2.10. Necessity is the one of the document (normalized kernels, then `B(w,1/n)` covered by discs of radius `ε/n`). Sufficiency there treats bulk and annulus separately, with the discs `B(w,0.5(1-|w|))` and `B(w,1/n)`; the document uses one scale and smaller discs. Give the reason: the points `w` with `z ∈ B(w,0.5(1-|w|))` are not in one disc of the hypothesis, so the radii have to be reduced anyway, and `BergmanMetric` needs the scale. Mention it also in C-06.
**9. G, Theorem 2.12, Step 2, choice of `r`.** Shorter and with an existing lemma: `corollary2_1_small` with `ε₀` and degree `max N 1` gives `γ'`; take `r` with `r-δ(1-r) = 1-γ'/max(N,1)`, that is `r = 1-γ'/((1+δ)max(N,1)) < 1`. Then no sign condition on `r-δ(1-r)` appears, as it would in (7).
**10. G, Theorem 2.12, constants.** `C` comes from an existential and may be `0`; replace it by `C+1` in `ε₀` and in the bounds. `A₁` in "Density" is not defined: `A₁ = 4C/(A c₃)`, so that `2‖p‖² ≤ A₁∑_L|p|²/k`. `B_L = 100C` must be positive in `IsSamplingBergman`: again `C+1`.
**11. G, Theorem 2.11.** The formula for `γ₀` has a power of `1-(1+δ)γ/n`, which may be negative for `γ₀ = 1`; say only: `γ₀` is half of the constant of `corollary2_1_small` for `ε = A'δ²/8`. This is what the proof uses.

## Notebook
**12. E-05, E-07, E-09: right.** E-07: the largest distance from `z` to `Δ(z,1/3)`, divided by `1-|z|`, tends to `1`; with `1/5` it is `< 1/2` and tends to `1/2`, so `1/5` is the best radius. The area is even at most `πn/(2γ)`.
**13. E-06: right** (the PDF has `Λ`, without prime, in the sums; `Λ'` only in the choice of `δ`). The last sentence needs `γ < 1/4`, or `n ≥ 2(1+δ)γ`: for `γ=1/4`, `δ=1`, `n=1` it says `1 > 1`. Add: in the last lines of p. 7608 "the separation `δ` of `Λ`" should be `Λ'`.
**14. E-08: right**, but in (b) the example has the point `1/n = 1 ∉ 𝔻` for `n=1`: write `1/(n+3)`, as in the Lean proof. Add that, after passing to a subsequence, multiplicities do exist when no point of `Λ` is in `∂B`.
**15. C-01..C-08: right** (C-07 also compared with p. 7613). **S-02, S-03, S-04: right**; in S-04 the limit gives the upper inequality with the same constant `B`.
**16. Missing in the notebook.**
- **Theorem 2.9 (ii), p. 7606.** (20) and (21) can only follow from (i) for `n ≥ n₀`: nothing is known about `Λ_n` for `n < n₀`. The same in Corollary 2.8, in "for all `n`" of Step 1 of Theorem 2.12, and in "`(Λ_n)` satisfies the upper inequality if and only if `μ_n` is a Carleson sequence" (p. 7607), which is for all `n`. Lean: `theorem2_9` has `n₀` in both conditions.
- **p. 7609–7610, end of Step 1.** "a suitable radius `r` that solely depends on these given constants": `r = r(N)` depends also on the degree of `p`, as Step 2 says. Only the constant in (27) is independent of `p`.
- **p. 7610, estimate of `III_n`.** The factor `c_γ^{-1}` is lost in the second inequality.
- **pp. 7605, 7611.** "Lemma 2.7" is Proposition 2.7.

## What was checked
- **Truth.** Every declaration was gone through with `n < γ`, `n = 1`, empty bulk, `B ≤ 0`, `C = 0`, `r ≤ 0`, `p = 0`, infinite `Λ`, measures with `μ(𝔻) = ∞`, and `L` with points outside the disc.
- **Faithfulness.** Constants are uniform in `n` and `Λ`, stronger than printed. `μ_n(B(z,(1-|z|²)/2))` needs no `∩ 𝔻`, because the disc is in `𝔻`; for `B(z,1/n)` the intersection is there. Theorems 1.1, 2.11, 2.12 agree with the paper, subsequences included.
- **Counterexamples** (`tendsto_sampleSum_printed_false`, `eq25_printed_false`) satisfy all the hypotheses of the paper: sets with one point; unions of two sets with one point.
- **Numerics.**

| Claim | Found |
|---|---|
| 2.7 (ii): quotient `≥ 1/400` | minimum 0.57 in 18000 random samples |
| `√K_n·ω ∈ [e^{-2}/2, √3] = [0.068, 1.7321]` | `[0.387, 1.73205]` for `n < 300` |
| `(1+1/n)^{2n+2} ≤ e⁴ = 54.6` | maximum 16 (`n=1`) |
| `K_n ≤ 3n²` | true for `n < 1000`, equality at `n=1` |
| at most `66n` discs in Corollary 2.8 | 33`n` |
| 2.10 (⇐), three cases, constant 4 | no failure in 200000 samples |
| `c₃ = 1-7e^{-6}`, `c₁ = 1-3e^{-2}` | 0.98265, 0.594 |
| 2.11: `4δ^{-2}(…) ≤ A'/2` for the chosen `γ₀` | true for `δ = 0.01, 0.3, 1` (`A' = 0.2`), `n < 3000` |
| area of `B(z,s) ∩ 𝔻` at least `πs²/4` | minimum ratio 0.40 |
| S-02: `#Λ ≤ B(n+1)` | true for random sets, `n = 3, 8` |

- **By hand.** The constants of F, item 1 (`15/17`, `17/15`, `3c'`), of F, items 2, 3, 6–8, and of G (`II_n ≤ (A/2)‖p‖²`).
- **Library names.** The names quoted in E, F, G that were searched exist, with the signatures that the documents assume, except for points 5 and 6 (b).
- **Interfaces.** Imports agree with the table of `README.md`. No duplicates, and no public statement is missing except for finding 1.
- **Later edits.** The working-tree changes of 24 Dec after `rv1` (Lemma 2.3 (i) with `γ₀ = 4`, `lemma2_3_i_three`, E-01, E-04, E-15) were compared with this part: E, item 2, and F, items 2 and 3, cite `lemma2_3_i_three` correctly, and no finding above changes.
