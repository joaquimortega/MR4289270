# Blueprint: Marcinkiewicz–Zygmund inequalities for polynomials in Bergman and Hardy spaces
Source: `literature/10.1007_s12220-020-00599-5.pdf` (journal version; authoritative). The TeX of arXiv v1 has the same mathematics with small differences (`NOTEBOOK.md`, "PDF and TeX").
Lean: library `MZPolynomials`, namespace `MZPolynomials`; dependency AnalysisToolkit v0.3.0 (Mathlib, Tau Ceti). Squares of norms and sums have values in `ℝ≥0∞`; `p.natDegree ≤ n` is `p ∈ 𝒫ₙ`.

| Module | Paper | Document | Depends on |
|---|---|---|---|
| `Defs` | all definitions | A | – |
| `SampleSum` | sampling sums | A | Defs |
| `BergmanNorm` | 2.1: (5)–(8), Corollary 2.1, density | B | SampleSum |
| `BergmanKernels` | 2.2: (9), (10), Lemmas 2.2, 2.3 | C | BergmanNorm |
| `Separation` | 2.3: (16)–(18), Lemma 2.6, Proposition 2.4 | D | BergmanKernels, SampleSum |
| `SamplingSubset` | Lemma 2.5 (Seip) | D | Separation |
| `UpperMZ` | Proposition 2.7, Corollary 2.8, Theorem 2.9 | E | Separation |
| `CarlesonSequences`, `BergmanMetric` | Theorem 2.10 and the Remark | F | Separation |
| `SamplingToMZ` | Theorem 2.11 = 1.1 (i) | G | SamplingSubset |
| `WeakLimits` | 2.5: weak limits, (25) | G | Separation |
| `MZToSampling` | Theorem 2.12 = 1.1 (ii) | G | SamplingToMZ, UpperMZ, WeakLimits |
| `HardyKernels` | 3.1: (28)–(35), Lemma 3.1 | H | BergmanNorm, SampleSum |
| `Reflection`, `TorusToHardy` | Lemma 3.3, Theorems 3.2, 1.2 | I | HardyKernels |
| `NoHardySampling` | no sampling sets in `H²` | J | HardyKernels |
| `Example` | the example (43), last remarks | J | Reflection, WeakLimits |

Notation of the documents: `K_n(z) = k_n(z,z)`, `‖p‖²` the norm of the section, `𝔻` the disc, `B(a,r)` discs, `|E|` area.
Rules for proofs: `GUIDE_impl.md`. Referees: `GUIDE_review.md`. Quality pass: `GUIDE_quality.md`, `QUALITY_PASS.md`.
