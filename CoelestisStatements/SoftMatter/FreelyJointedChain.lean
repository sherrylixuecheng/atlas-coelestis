import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-!
# PS-07 · Ideal chain statistics: freely jointed and freely rotating chains (statement)

**Theory.** An ideal polymer chain of `N` bonds is described by its bond vectors `r₀, …, r_{N-1}`;
the end-to-end vector is `R = ∑ᵢ rᵢ`. Interactions between monomers far apart along the chain
(excluded volume) are ignored. In the *freely jointed chain* (Kuhn 1934) the bonds have fixed
length `b` and independent, uniformly random orientations, which gives `⟨R⟩ = 0` and
`⟨R²⟩ = N b²`. In the *freely rotating chain* consecutive bonds keep a fixed angle and rotate
freely about the previous bond, so that the bond correlations decay geometrically,
`⟨rᵢ · rⱼ⟩ = b² c^|i-j|` with `c = cos θ` (θ the angle between successive bond vectors); then
`⟨R²⟩ = N b² (1 + c)/(1 - c) - 2 b² c (1 - c^N)/(1 - c)²` exactly, and the characteristic ratio
`C_N = ⟨R²⟩/(N b²)` tends to `C_∞ = (1 + c)/(1 - c)`.

**Setting.** Bond vectors take values in any real inner product space `E` (physically
`EuclideanSpace ℝ (Fin 3)`), and averages `⟨·⟩` are Bochner integrals `∫ ω, · ∂μ` over a measure
space `(Ω, μ)` (a probability space where the result needs one). The statements are:

* `endToEnd_mean_eq_zero`: zero-mean integrable bonds give `⟨R⟩ = 0`.
* `endToEnd_meanSq_eq_sum_correlations`: `⟨‖R‖²⟩ = ∑ᵢ ∑ⱼ ⟨⟪rᵢ, rⱼ⟫⟩` (the general identity).
* `freelyJointed_meanSq`: uncorrelated bonds of mean-square length `b²` give `⟨‖R‖²⟩ = N b²`.
* `freelyJointed_of_indep`: the freely jointed chain itself, from explicit hypotheses — bonds of
  length `b` almost surely, pairwise independent, each with a distribution symmetric under
  `r ↦ -r` (implied by, and weaker than, uniform orientation) — gives `⟨R⟩ = 0` and
  `⟨‖R‖²⟩ = N b²`.
* `latticeChain_average`: the discrete freely jointed chain on a lattice (bond directions from a
  finite set of vectors of length `b` summing to zero, e.g. the 6 cubic-lattice directions), all
  `|D|^N` conformations equally weighted: mean `R` is `0`, mean `‖R‖²` is `N b²`, as finite sums.
* `freelyRotating_meanSq`: with the correlation law `⟨⟪rᵢ, rⱼ⟫⟩ = b² c^|i-j|` (`c ≠ 1`) as
  hypothesis, the exact finite-`N` formula above.
* `freelyRotating_characteristicRatio`: for an infinite bond sequence with that correlation law,
  `b ≠ 0` and `|c| < 1`, `⟨‖R_N‖²⟩/(N b²) → (1 + c)/(1 - c)`.
* `isotropicBond_moments`: a bond in `ℝ^d` of length `b` a.s. whose law is invariant under every
  linear isometry has mean `0` and covariance `(b²/d) I`.
* `freelyJointed_gaussian_limit`: i.i.d. isotropic bonds of length `b` in `ℝ³` give
  `R_N/√N → N(0, (b²/3) I)` in distribution (Mathlib's multivariate central limit theorem).
* `IsFreelyRotatingChain`, `freelyRotating_correlation`, `freelyRotating_meanSq_of_model`: the
  freely rotating chain model (bond length `b`, fixed bond angle `θ`, torsion angles uniform on
  `[0, 2π)` and independent of the past) gives `⟨rᵢ · rⱼ⟩ = b² cos^|i−j| θ` and the exact `⟨R²⟩`.

**Not covered here.** The correlation law `⟨rᵢ · rⱼ⟩ = b² cos^|i-j| θ` enters `freelyRotating_meanSq` and
`freelyRotating_characteristicRatio` as a hypothesis; `freelyRotating_correlation` derives it from
the chain model (fixed bond angle, uniform torsion independent of the past). The radius of gyration, hindered rotation and
excluded-volume (real-chain) statistics are not covered. The Gaussian limit is the central limit
theorem in distribution (`R_N/√N → N(0, (b²/3) I)`); a local limit theorem for the density of
`R_N` is not covered.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SoftMatter/FreelyJointedChain.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id PS-07
(propositions PS-07.1–PS-07.11).
-/

namespace Coelestis.SoftMatter

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Mean end-to-end vector vanishes.** If every bond vector `r i` of a chain of `N` bonds is
integrable with mean zero, the end-to-end vector `R = ∑ᵢ rᵢ` has mean zero: `⟨R⟩ = 0`. -/
theorem endToEnd_mean_eq_zero [CompleteSpace E] {μ : Measure Ω} {N : ℕ} (r : Fin N → Ω → E)
    (hint : ∀ i, Integrable (r i) μ) (hmean : ∀ i, ∫ ω, r i ω ∂μ = 0) :
    ∫ ω, ∑ i, r i ω ∂μ = 0 := by
  sorry

/-- **Mean-square end-to-end distance as a sum of bond correlations.** For any chain of `N` bonds
whose pair products `⟪rᵢ, rⱼ⟫` are integrable, `⟨‖R‖²⟩ = ∑ᵢ ∑ⱼ ⟨⟪rᵢ, rⱼ⟫⟩`. -/
theorem endToEnd_meanSq_eq_sum_correlations {μ : Measure Ω} {N : ℕ} (r : Fin N → Ω → E)
    (hint : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ) :
    ∫ ω, ‖∑ i, r i ω‖ ^ 2 ∂μ = ∑ i, ∑ j, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ := by
  sorry

/-- **Freely jointed chain, `⟨R²⟩ = N b²` (uncorrelated bonds).** If the bond correlations are
`⟨⟪rᵢ, rⱼ⟫⟩ = b²` for `i = j` and `0` for `i ≠ j`, then `⟨‖R‖²⟩ = N b²`. -/
theorem freelyJointed_meanSq {μ : Measure Ω} {N : ℕ} (r : Fin N → Ω → E) (b : ℝ)
    (hint : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hcorr : ∀ i j, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = if i = j then b ^ 2 else 0) :
    ∫ ω, ‖∑ i, r i ω‖ ^ 2 ∂μ = N * b ^ 2 := by
  sorry

/-- **Freely jointed chain from independent, randomly oriented bonds.** On a probability space,
let the `N` bond vectors be a.e. strongly measurable, of length `b` almost surely, pairwise
independent, and each distributed symmetrically under inversion `r ↦ -r` (as for a uniformly
oriented bond). Then `⟨R⟩ = 0` and `⟨‖R‖²⟩ = N b²`. -/
theorem freelyJointed_of_indep [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (r : Fin N → Ω → E) (b : ℝ)
    (hmeas : ∀ i, AEStronglyMeasurable (r i) μ)
    (hlen : ∀ i, ∀ᵐ ω ∂μ, ‖r i ω‖ = b)
    (hsymm : ∀ i, μ.map (r i) = μ.map (fun ω => -r i ω))
    (hindep : Pairwise fun i j => IndepFun (r i) (r j) μ) :
    ∫ ω, ∑ i, r i ω ∂μ = 0 ∧ ∫ ω, ‖∑ i, r i ω‖ ^ 2 ∂μ = N * b ^ 2 := by
  sorry

/-- **Freely rotating chain, exact finite-`N` result.** If the bond correlations decay as
`⟨⟪rᵢ, rⱼ⟫⟩ = b² c^|i-j|` with `c ≠ 1` (for the freely rotating chain `c = cos θ`), then
`⟨‖R‖²⟩ = N b² (1 + c)/(1 - c) - 2 b² c (1 - c^N)/(1 - c)²`. -/
theorem freelyRotating_meanSq {μ : Measure Ω} {N : ℕ} (r : Fin N → Ω → E) (b c : ℝ)
    (hc : c ≠ 1)
    (hint : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hcorr : ∀ i j, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = b ^ 2 * c ^ Int.natAbs ((i : ℤ) - j)) :
    ∫ ω, ‖∑ i, r i ω‖ ^ 2 ∂μ =
      N * b ^ 2 * (1 + c) / (1 - c) - 2 * b ^ 2 * c * (1 - c ^ N) / (1 - c) ^ 2 := by
  sorry

/-- **Freely rotating chain, characteristic ratio `C_∞ = (1 + c)/(1 - c)`.** For an infinite
sequence of bonds with `⟨⟪rᵢ, rⱼ⟫⟩ = b² c^|i-j|`, `b ≠ 0` and `|c| < 1`, the characteristic ratio
`C_N = ⟨‖R_N‖²⟩/(N b²)` of the first `N` bonds tends to `(1 + c)/(1 - c)` as `N → ∞`. -/
theorem freelyRotating_characteristicRatio {μ : Measure Ω} (r : ℕ → Ω → E) (b c : ℝ)
    (hb : b ≠ 0) (hc : |c| < 1)
    (hint : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hcorr : ∀ i j : ℕ, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = b ^ 2 * c ^ Int.natAbs ((i : ℤ) - j)) :
    Tendsto (fun N : ℕ => (∫ ω, ‖∑ i ∈ Finset.range N, r i ω‖ ^ 2 ∂μ) / (N * b ^ 2))
      atTop (𝓝 ((1 + c) / (1 - c))) := by
  sorry

/-- **Discrete freely jointed chain (lattice model).** Each bond takes one of finitely many
directions `e d` (`d : D`), all of length `b` and summing to zero (e.g. the six directions
`±b x̂, ±b ŷ, ±b ẑ` of the simple cubic lattice). Averaged with equal weight over all `|D|^N`
conformations of `N` bonds, the end-to-end vector has mean `0` and mean square `N b²`. -/
theorem latticeChain_average {D : Type*} [Fintype D] [Nonempty D] (e : D → E) (b : ℝ)
    (hsum : ∑ d, e d = 0) (hlen : ∀ d, ‖e d‖ = b) (N : ℕ) :
    ((Fintype.card D : ℝ) ^ N)⁻¹ • ∑ σ : Fin N → D, ∑ i, e (σ i) = 0 ∧
      (∑ σ : Fin N → D, ‖∑ i, e (σ i)‖ ^ 2) / (Fintype.card D : ℝ) ^ N = N * b ^ 2 := by
  sorry

/-! ## PS-07.8–PS-07.9 · Gaussian end-to-end distribution (central limit theorem)

Restores the Gaussian part of the ideal-chain theory. An isotropic bond of fixed length `b` in
`ℝ^d` has mean `0` and covariance `(b²/d) I` (proved from invariance of its law under every linear
isometry, using only a coordinate sign flip, a coordinate swap and `|r|² = b²`). For i.i.d. such
bonds in `ℝ³`, Mathlib's multivariate central limit theorem
(`ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum`) then gives
`R_N/√N → N(0, (b²/3) I)` in distribution. Statement and proof added by Claude Opus 5.5 medium,
2026-12-25.
-/

section GaussianLimit

/-- **Moments of an isotropic bond.** Let a random bond vector `X` in `ℝ^d` (`d = card ι ≥ 1`)
have length `b` almost surely and a distribution invariant under every linear isometry
(isotropy). Then `X` has mean `0` and covariance matrix `(b² / d) I`. -/
theorem isotropicBond_moments {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Ω → EuclideanSpace ℝ ι) (b : ℝ)
    (hmeas : AEMeasurable X μ) (hlen : ∀ᵐ ω ∂μ, ‖X ω‖ = b)
    (hiso : ∀ U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι,
      μ.map (fun ω => U (X ω)) = μ.map X) :
    μ[X] = 0 ∧
      ∀ i j, cov[(X · i), (X · j); μ] =
        ((b ^ 2 / Fintype.card ι) • (1 : Matrix ι ι ℝ)) i j := by
  sorry

/-- **Gaussian end-to-end distribution of the freely jointed chain (Kuhn).** Let the bonds
`r 0, r 1, …` of a chain in `ℝ³` be independent and identically distributed, each of length `b`
almost surely and isotropically oriented (its law invariant under every rotation and reflection).
Then the rescaled end-to-end vector `R_N / √N = (√N)⁻¹ ∑_{i<N} rᵢ` converges in distribution to
the centred Gaussian with covariance `(b²/3) I`, i.e. density `(3/(2π N b²))^{3/2}
exp(−3R²/(2N b²))` for `R_N`. -/
theorem freelyJointed_gaussian_limit {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (r : ℕ → Ω → EuclideanSpace ℝ (Fin 3)) (b : ℝ)
    (hlen : ∀ᵐ ω ∂μ, ‖r 0 ω‖ = b)
    (hiso : ∀ U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      μ.map (fun ω => U (r 0 ω)) = μ.map (r 0))
    (hindep : iIndepFun r μ) (hident : ∀ i, IdentDistrib (r i) (r 0) μ μ)
    (Y : Ω' → EuclideanSpace ℝ (Fin 3))
    (hY : HasLaw Y (multivariateGaussian 0 ((b ^ 2 / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) ν) :
    TendstoInDistribution (fun (N : ℕ) ω => (√(N : ℝ))⁻¹ • ∑ i ∈ Finset.range N, r i ω) atTop Y
      (fun _ => μ) ν := by
  sorry

end GaussianLimit

/-! ## PS-07.10–PS-07.11 · The freely rotating chain correlation law from the chain model

Closes the derivation that PS-07.6 and PS-10.9 took as a hypothesis. The model
(`IsFreelyRotatingChain`): bonds of length `b`, each making the fixed angle `θ` with the previous
bond, `r_{i+1} = cos θ · rᵢ + b sin θ (cos φ_{i+1} · uᵢ + sin φ_{i+1} · vᵢ)` with an orthonormal frame
`uᵢ, vᵢ ⟂ rᵢ` determined by the past, and torsion angles `φ_{i+1}` uniform on `[0, 2π)` and
independent of the past (a filtration `F` to which `r`, `u`, `v` are adapted). Then every bond has
length `b`, the torsion terms average to zero, and `⟨rᵢ · rⱼ⟩ = b² cos^|i−j| θ` (PS-07.10); with
PS-07.6 this gives the exact `⟨R²⟩` of the model (PS-07.11). Statement and proof added by
Claude Opus 5.5 medium, 2026-12-25.
-/

section FreelyRotatingModel

/-- **The freely rotating chain model.** Bonds `r i` (with orthonormal frames `u i`, `v i`
perpendicular to `r i`) are adapted to a filtration `F` of the past; the first bond has length
`b`; each next bond makes the fixed angle `θ` with the previous one,
`r (i+1) = cos θ · r i + b sin θ (cos φ_{i+1} · u i + sin φ_{i+1} · v i)`,
where the torsion angle `φ_{i+1}` is uniform on `[0, 2π)` and independent of the past `F i`. -/
def IsFreelyRotatingChain (μ : Measure Ω) (F : ℕ → MeasurableSpace Ω) (r u v : ℕ → Ω → E)
    (φ : ℕ → Ω → ℝ) (b θ : ℝ) : Prop :=
  (∀ i, F i ≤ ‹MeasurableSpace Ω›) ∧ Monotone F ∧
  (∀ i, StronglyMeasurable[F i] (r i) ∧ StronglyMeasurable[F i] (u i) ∧
    StronglyMeasurable[F i] (v i)) ∧
  (∀ ω, ‖r 0 ω‖ = b) ∧
  (∀ i ω, ‖u i ω‖ = 1 ∧ ‖v i ω‖ = 1 ∧ ⟪u i ω, v i ω⟫ = 0 ∧ ⟪r i ω, u i ω⟫ = 0 ∧
    ⟪r i ω, v i ω⟫ = 0) ∧
  (∀ i ω, r (i + 1) ω = Real.cos θ • r i ω +
    (b * Real.sin θ) • (Real.cos (φ (i + 1) ω) • u i ω + Real.sin (φ (i + 1) ω) • v i ω)) ∧
  (∀ i, pdf.IsUniform (φ (i + 1)) (Set.Ico 0 (2 * Real.pi)) μ ∧
    Indep (MeasurableSpace.comap (φ (i + 1)) inferInstance) (F i) μ)

/-- **Freely rotating chain correlation law (derived).** In the freely rotating chain model
(fixed bond angle `θ`, bond length `b`, torsion angles uniform on `[0, 2π)` and independent of
the past), every bond correlation is integrable and `⟨rᵢ · rⱼ⟩ = b² cos^|i−j| θ`. -/
theorem freelyRotating_correlation {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : ℕ → MeasurableSpace Ω} {r u v : ℕ → Ω → E} {φ : ℕ → Ω → ℝ} {b θ : ℝ}
    (h : IsFreelyRotatingChain μ F r u v φ b θ) (i j : ℕ) :
    Integrable (fun ω => ⟪r i ω, r j ω⟫) μ ∧
      ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = b ^ 2 * Real.cos θ ^ Int.natAbs ((i : ℤ) - j) := by
  sorry

/-- **Freely rotating chain, exact `⟨R²⟩` from the model.** For the first `N` bonds of the
freely rotating chain model with `cos θ ≠ 1`,
`⟨R²⟩ = N b² (1 + c)/(1 − c) − 2 b² c (1 − c^N)/(1 − c)²`, `c = cos θ`; the correlation law is
derived (PS-07.10), not assumed. -/
theorem freelyRotating_meanSq_of_model {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : ℕ → MeasurableSpace Ω} {r u v : ℕ → Ω → E} {φ : ℕ → Ω → ℝ} {b θ : ℝ}
    (h : IsFreelyRotatingChain μ F r u v φ b θ) (hc : Real.cos θ ≠ 1) (N : ℕ) :
    ∫ ω, ‖∑ i ∈ Finset.range N, r i ω‖ ^ 2 ∂μ =
      N * b ^ 2 * (1 + Real.cos θ) / (1 - Real.cos θ) -
        2 * b ^ 2 * Real.cos θ * (1 - Real.cos θ ^ N) / (1 - Real.cos θ) ^ 2 := by
  sorry

end FreelyRotatingModel

end Coelestis.SoftMatter
