/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Definitions

The definitions of K. Gröchenig, J. Ortega-Cerdà, *Marcinkiewicz–Zygmund inequalities for
polynomials in Bergman and Hardy spaces*, J. Geom. Anal. 31 (2021), 7595–7619.

Polynomials are `ℂ[X]`, and `𝒫ₙ` is the set of the polynomials `p` with `p.natDegree ≤ n`. Squares
of norms and sampling sums have values in `[0, ∞]`, so that no summability has to be assumed: a
finite upper bound for a sampling sum contains its convergence.
-/

@[expose] public section

open MeasureTheory Metric Polynomial Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MZPolynomials

/-! ### Regions of the disc -/

/-- The disc `B_{1 - γ/n}` of (3), the "bulk" for the polynomials of degree `n`. -/
def bulk (γ : ℝ) (n : ℕ) : Set ℂ := {z | ‖z‖ < 1 - γ / n}

/-- The annulus `C_{γ/n}` of (4), of width `γ / n`, at the boundary of the unit disc. -/
def annulus (γ : ℝ) (n : ℕ) : Set ℂ := {z | 1 - γ / n ≤ ‖z‖ ∧ ‖z‖ < 1}

/-- The annulus `A_{γ/n}` of (33), on both sides of the unit circle. -/
def wideAnnulus (γ : ℝ) (n : ℕ) : Set ℂ := {z | 1 - γ / n ≤ ‖z‖ ∧ ‖z‖ ≤ (1 - γ / n)⁻¹}

/-! ### The Bergman space -/

/-- The square of the norm of the Bergman space, `‖f‖² = (1/π) ∫_𝔻 |f|²`, see (5). -/
noncomputable def bergmanSq (f : ℂ → ℂ) : ℝ≥0∞ :=
  (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z in ball (0 : ℂ) 1, ‖f z‖ₑ ^ 2

/-- The Bergman space `A²(𝔻)`: the holomorphic functions in the unit disc with finite norm. -/
structure MemBergman (f : ℂ → ℂ) : Prop where
  /-- `f` is holomorphic in the unit disc. -/
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  /-- `f` has finite norm. -/
  bergmanSq_lt_top : bergmanSq f < ∞

/-- The reproducing kernel (10) of the Bergman space, `k(z, w) = (1 - z w̄)⁻²`. -/
noncomputable def bergmanKernel (z w : ℂ) : ℂ := 1 / (1 - z * conj w) ^ 2

/-- The reproducing kernel (9) of `𝒫ₙ` in the Bergman space, `kₙ(z, w) = ∑_{k ≤ n} (k+1) (z w̄)ᵏ`.
-/
noncomputable def bergmanKernelN (n : ℕ) (z w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), ((k : ℂ) + 1) * (z * conj w) ^ k

/-- The normalized kernel `κₙ(z, w) = kₙ(z, w) / √kₙ(w, w)`. -/
noncomputable def normKernelN (n : ℕ) (z w : ℂ) : ℂ :=
  bergmanKernelN n z w / (√‖bergmanKernelN n w w‖ : ℝ)

/-! ### Sampling sets and Marcinkiewicz–Zygmund families -/

/-- The sampling sum `∑_{λ ∈ Λ} |f(λ)|² / K(λ, λ)`. -/
noncomputable def sampleSum (K : ℂ → ℂ → ℂ) (Λ : Set ℂ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ∑' a : Λ, ‖f a‖ₑ ^ 2 / ‖K a a‖ₑ

/-- `Λ` is a sampling set for the Bergman space, see (2). -/
def IsSamplingBergman (Λ : Set ℂ) : Prop :=
  Λ ⊆ ball 0 1 ∧ ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ f : ℂ → ℂ, MemBergman f →
    ENNReal.ofReal A * bergmanSq f ≤ sampleSum bergmanKernel Λ f ∧
      sampleSum bergmanKernel Λ f ≤ ENNReal.ofReal B * bergmanSq f

/-- The upper Marcinkiewicz–Zygmund inequality with constant `B`, for the degree `n` and the set
`Λ`, in the Bergman space. -/
def UpperMZAt (B : ℝ) (n : ℕ) (Λ : Set ℂ) : Prop :=
  ∀ p : ℂ[X], p.natDegree ≤ n →
    sampleSum (bergmanKernelN n) Λ (fun z ↦ p.eval z) ≤
      ENNReal.ofReal B * bergmanSq fun z ↦ p.eval z

/-- `(Λₙ)` is a Marcinkiewicz–Zygmund family for `𝒫ₙ` in the Bergman space, see (1). -/
def IsMZBergman (Λ : ℕ → Set ℂ) : Prop :=
  (∀ n, Λ n ⊆ ball 0 1) ∧ ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, (Λ n).Finite ∧
    ∀ p : ℂ[X], p.natDegree ≤ n →
      ENNReal.ofReal A * bergmanSq (fun z ↦ p.eval z) ≤
          sampleSum (bergmanKernelN n) (Λ n) (fun z ↦ p.eval z) ∧
        sampleSum (bergmanKernelN n) (Λ n) (fun z ↦ p.eval z) ≤
          ENNReal.ofReal B * bergmanSq fun z ↦ p.eval z

/-! ### Separation -/

/-- The pseudohyperbolic distance `d(z, w) = |(z - w) / (1 - z w̄)|`. -/
noncomputable def pseudoDist (z w : ℂ) : ℝ := ‖(z - w) / (1 - z * conj w)‖

/-- The hyperbolic disc `Δ(w, ρ) = {z ∈ 𝔻 : d(z, w) < ρ}`. -/
def hypDisc (w : ℂ) (ρ : ℝ) : Set ℂ := {z | ‖z‖ < 1 ∧ pseudoDist z w < ρ}

/-- `Λ` is uniformly discrete: `d(a, b) ≥ δ > 0` for all different points `a, b` of `Λ`. -/
def IsUniformlyDiscrete (Λ : Set ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ pseudoDist a b

/-- `Λ` is `δ`-separated: the Euclidean discs `B(λ, δ (1 - |λ|))`, `λ ∈ Λ`, are disjoint. -/
def IsDeltaSeparated (δ : ℝ) (Λ : Set ℂ) : Prop :=
  Λ.PairwiseDisjoint fun a ↦ ball a (δ * (1 - ‖a‖))

/-! ### Carleson sequences and the first Bergman metric -/

/-- `(μₙ)` is a Carleson sequence for polynomials in the Bergman space, see (22). -/
def IsCarlesonSeq (μ : ℕ → Measure ℂ) : Prop :=
  ∃ C : ℝ≥0, ∀ n : ℕ, 1 ≤ n → ∀ p : ℂ[X], p.natDegree ≤ n →
    ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ^ 2 ∂μ n ≤ C * ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ^ 2

/-- The length of the curve `c : [0, 1] → 𝔻` for the first Bergman metric `kₙ(z, z) ds²`. -/
noncomputable def bergmanLength (n : ℕ) (c : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ t in Icc (0 : ℝ) 1,
    ENNReal.ofReal √‖bergmanKernelN n (c t) (c t)‖ * ‖derivWithin c (Icc 0 1) t‖ₑ

/-- The disc `Dₙ(z, r)` of the first Bergman metric: the points of the unit disc that can be joined
with `z` by a `C¹` curve of the unit disc of length less than `r`. -/
def bergmanDisc (n : ℕ) (z : ℂ) (r : ℝ) : Set ℂ :=
  {w | ∃ c : ℝ → ℂ, ContDiffOn ℝ 1 c (Icc 0 1) ∧ MapsTo c (Icc 0 1) (ball 0 1) ∧
    c 0 = z ∧ c 1 = w ∧ bergmanLength n c < ENNReal.ofReal r}

/-! ### Weak limits -/

/-- `(Λₙ)` converges weakly to `Λ`, Section 2.5: for every compact disc `B` of the unit disc the
Hausdorff distance between `(Λₙ ∩ B) ∪ ∂B` and `(Λ ∩ B) ∪ ∂B` tends to `0`. -/
def WeaklyConverges (Λ : ℕ → Set ℂ) (L : Set ℂ) : Prop :=
  ∀ (c : ℂ) (r : ℝ), 0 < r → closedBall c r ⊆ ball 0 1 →
    Tendsto (fun n ↦ hausdorffDist (Λ n ∩ closedBall c r ∪ sphere c r)
      (L ∩ closedBall c r ∪ sphere c r)) atTop (𝓝 0)

/-- Weak convergence for a distance function `d` on the unit disc: the Hausdorff distance for `d`
between `(Λₙ ∩ B) ∪ ∂B` and `(Λ ∩ B) ∪ ∂B` tends to `0`. -/
def WeaklyConvergesFor (d : ℂ → ℂ → ℝ) (Λ : ℕ → Set ℂ) (L : Set ℂ) : Prop :=
  ∀ (c : ℂ) (r : ℝ), 0 < r → closedBall c r ⊆ ball 0 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    (∀ x ∈ Λ n ∩ closedBall c r ∪ sphere c r, ∃ y ∈ L ∩ closedBall c r ∪ sphere c r, d x y < ε) ∧
      ∀ y ∈ L ∩ closedBall c r ∪ sphere c r, ∃ x ∈ Λ n ∩ closedBall c r ∪ sphere c r, d x y < ε

/-! ### The Hardy space -/

/-- The square of the norm of the Hardy space, as the supremum of the means over the circles of
radius `r < 1`. For a polynomial it is the mean (28) over the unit circle, see
`hardySq_eval_eq_circleAverage`. -/
noncomputable def hardySq (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ r ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r)

/-- The Hardy space `H²(𝔻)`. -/
structure MemHardy (f : ℂ → ℂ) : Prop where
  /-- `f` is holomorphic in the unit disc. -/
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  /-- `f` has finite norm. -/
  hardySq_lt_top : hardySq f < ∞

/-- The reproducing kernel (32) of the Hardy space, `k(z, w) = (1 - z w̄)⁻¹`. -/
noncomputable def hardyKernel (z w : ℂ) : ℂ := 1 / (1 - z * conj w)

/-- The reproducing kernel (31) of `𝒫ₙ` in the Hardy space, `kₙ(z, w) = ∑_{k ≤ n} (z w̄)ᵏ`. -/
noncomputable def hardyKernelN (n : ℕ) (z w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (z * conj w) ^ k

/-- `Λ` is a sampling set for the Hardy space, see (2). -/
def IsSamplingHardy (Λ : Set ℂ) : Prop :=
  Λ ⊆ ball 0 1 ∧ ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ f : ℂ → ℂ, MemHardy f →
    ENNReal.ofReal A * hardySq f ≤ sampleSum hardyKernel Λ f ∧
      sampleSum hardyKernel Λ f ≤ ENNReal.ofReal B * hardySq f

/-- `(Λₙ)` is a Marcinkiewicz–Zygmund family for `𝒫ₙ` in the Hardy space, see (1). As in Section 3
of the paper, the points may be outside the unit disc. -/
def IsMZHardy (Λ : ℕ → Set ℂ) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, (Λ n).Finite ∧
    ∀ p : ℂ[X], p.natDegree ≤ n →
      ENNReal.ofReal A * hardySq (fun z ↦ p.eval z) ≤
          sampleSum (hardyKernelN n) (Λ n) (fun z ↦ p.eval z) ∧
        sampleSum (hardyKernelN n) (Λ n) (fun z ↦ p.eval z) ≤
          ENNReal.ofReal B * hardySq fun z ↦ p.eval z

/-- `(Λₙ)` is a Marcinkiewicz–Zygmund family for `𝒫ₙ` in `L²(𝕋)`: the points are in the unit circle,
the norm is the one of `L²` of the circle and the weights are `1/n`, as in Theorem 1.2. -/
def IsMZTorus (Λ : ℕ → Set ℂ) : Prop :=
  (∀ n, Λ n ⊆ sphere 0 1) ∧ ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, (Λ n).Finite ∧
    ∀ p : ℂ[X], p.natDegree ≤ n →
      ENNReal.ofReal (A * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1) ≤
          ∑' a : Λ n, ‖p.eval (a : ℂ)‖ₑ ^ 2 / n ∧
        ∑' a : Λ n, ‖p.eval (a : ℂ)‖ₑ ^ 2 / n ≤
          ENNReal.ofReal (B * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1)

/-- The projection `z ↦ z / |z|` of `ℂ \ {0}` onto the unit circle. -/
noncomputable def circleProj (z : ℂ) : ℂ := z / ‖z‖

/-! ### The example at the end of the paper -/

/-- The sets (43): the `n` points `(1 - γ/n) e^{2πik/n}` and the point `αₙ e^{2πi/n²}`. -/
noncomputable def exampleSet (γ : ℝ) (α : ℕ → ℝ) (n : ℕ) : Set ℂ :=
  (range fun k : Fin n ↦ ((1 - γ / n : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * k / n)) ∪
    {(α n : ℂ) * Complex.exp (2 * Real.pi * Complex.I / n ^ 2)}

/-- The Stolz angle `Γ(ζ) = {z ∈ 𝔻 : |z - ζ| < (1 + a) (1 - |z|)}`. -/
def stolzAngle (a : ℝ) (ζ : ℂ) : Set ℂ := {z | ‖z‖ < 1 ∧ ‖z - ζ‖ / (1 - ‖z‖) < 1 + a}

/-- `Λ` is PT-sampling for the Hardy space: `‖M_Λ f‖_{L²(𝕋)} ≥ c ‖f‖`, where `M_Λ f(ζ)` is the
supremum of `|f|` in `Γ(ζ) ∩ Λ`. -/
def IsPTSampling (a : ℝ) (Λ : Set ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ f : ℂ → ℂ, MemHardy f →
    ENNReal.ofReal c * hardySq f ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc 0 (2 * Real.pi), (⨆ z ∈ stolzAngle a (circleMap 0 1 θ) ∩ Λ, ‖f z‖ₑ) ^ 2

end MZPolynomials
