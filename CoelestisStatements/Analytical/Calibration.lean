import ChemPaperLib.AnalyticalChemistry.UncertaintyPropagation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# AN-08 · Linear calibration, standard addition and detection limit (statement)

**Theory.** A calibration measures responses `yᵢ` of standards with known amounts `xᵢ` and models
them by a straight line `y = a + b x` with sensitivity `b ≠ 0`. The ordinary least-squares line has
slope `b̂ = S_xy / S_xx` and intercept `â = ȳ − b̂ x̄`, where `x̄`, `ȳ` are the means,
`S_xx = Σ (xᵢ − x̄)²` and `S_xy = Σ (xᵢ − x̄)(yᵢ − ȳ)`. An unknown with response `y₀` is read off the
line by inverse prediction `x₀ = (y₀ − a) / b`. In standard addition the unknown amount `cₓ` is
spiked with known additions `cᵢ`; a matrix effect that changes only the sensitivity `k` gives
responses `k (cₓ + cᵢ)`, and the addition line has intercept-to-slope ratio `cₓ` (x-intercept
`−cₓ`) whatever `k` is. Currie (1968) set the critical level `L_C = z₁₋α σ₀`, above which a blank
reading (normal, mean `0`, standard deviation `σ₀`) is called "detected" with false-positive
probability `α`, and the detection limit `L_D = L_C + z₁₋β σ_D`, the true net signal whose
reading (normal, mean `L_D`, standard deviation `σ_D`) falls at or below `L_C` with
false-negative probability `β`.

**Setting and assumptions.** The standards are indexed by any finite type `ι`; the hypothesis
`∃ i j, x i ≠ x j` (not all standards equal) is what makes `S_xx > 0` and the fit unique.
Part 1 (least squares, exact recovery, linearity) is deterministic and needs no error model.
Unbiasedness (AN-08.5, AN-08.6) takes errors `εᵢ` on a probability space that are integrable with
mean zero; independence, equal variances and Gaussianity are not needed for it. The slope
variance `σ² / S_xx` (AN-08.7) is the AN-04 propagated variance `Σ (wᵢ σ)²` of the linear estimator
`b̂ = Σ wᵢ yᵢ` with independent homoscedastic errors of standard deviation `σ` (FormalChem's
first-order formula, exact here because `b̂` is linear in `y`); it is stated for `ι = Fin n`,
the index type of FormalChem's definition. The Currie part uses Mathlib's `gaussianReal`; the
standard normal quantile `z` is given by the hypothesis `Φ z = 1 − α` (`Φ = stdNormalCDF`,
Mathlib's `cdf (gaussianReal 0 1)`), and AN-08.13 proves that such a `z` exists and is unique
for `0 < α < 1`. Standard deviations are `ℝ≥0` with `σ > 0`.

**Proof sketch.** The residuals of the fitted line satisfy the normal equations `Σ rᵢ = 0` and
`Σ rᵢ xᵢ = 0`, so `RSS(a, b) = RSS(â, b̂) + Σ ((â − a) + (b̂ − b) xᵢ)²`; the last sum vanishes only
if `(a, b) = (â, b̂)` because two `xᵢ` differ. `b̂ = Σ wᵢ yᵢ` with `wᵢ = (xᵢ − x̄)/S_xx`, which
gives linearity, unbiasedness by linearity of the integral, and `Σ wᵢ² = 1/S_xx`. Currie: a
normal `N(μ, σ²)` is the image of `N(0, 1)` under `t ↦ μ + σ t` (`gaussianReal_map_const_mul`,
`gaussianReal_map_const_add`); `{t | σ t > z σ} = (z, ∞)` and `{t | L_D + σ_D t ≤ L_C} = {t | −t ≥ z}`,
and the standard normal is symmetric and has no atoms. Continuity and strict monotonicity of `Φ`
come from the absence of atoms and from `volume ≪ gaussianReal 0 1`.

**Not covered here.** The numerical value `L_D ≈ 3.29 σ₀` for `α = β = 0.05`: AN-08.16 proves
`L_D = 2 z σ₀` when `α = β` and `σ_D = σ₀`, but the bound `z₀.₉₅ ≈ 1.645` is not formalized.
The sampling distributions of `â`, `b̂` and `x₀` (normality, Student-t confidence and prediction
intervals, Fieller's interval), the variance of the intercept and the covariance of `â` and `b̂`,
estimating `σ` from residuals, weighted (heteroscedastic) and nonlinear calibration, blank
correction and additive interferences in standard addition, and Currie's determination limit
`L_Q`. The slope variance is the AN-04 formula, not a measure-theoretic `Var[b̂]`.

**Propagation of uncertainty (AN-08.26 to AN-08.29; derivation for the imported AN-04).** For
square-integrable inputs `Xᵢ` the variance of an affine response `c + Σ gᵢ Xᵢ` is the covariance
quadratic form `Σᵢ Σⱼ gᵢ gⱼ cov(Xᵢ, Xⱼ)` (AN-08.26). For a measurable response `f` differentiable at
`m` and inputs bounded within `R` of `m`, the scaled inputs `m + ε (X − m)` give
`Var f / ε² → Σᵢ Σⱼ ∂ᵢf ∂ⱼf cov(Xᵢ, Xⱼ)` as `ε → 0`, `ε ≠ 0` (AN-08.27): this is first-order
propagation as a small-noise limit. For independent inputs bounded around non-zero centres the
relative variances add for a product (AN-08.28) and a quotient (AN-08.29). Boundedness cannot be
dropped: for Gaussian `X` with mean `0` and `f(x) = x + exp(x⁴)`, `f(ε X)` is not square integrable
for any `ε ≠ 0`, so Mathlib's variance is `0` while the formula gives `Var X`.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Analytical/Calibration.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements.
Catalogue id AN-08 (propositions AN-08.1 to AN-08.16 and AN-08.26 to AN-08.29).
-/

namespace Coelestis.Analytical

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

section LeastSquares

variable {ι : Type*} [Fintype ι]

/-- Mean `x̄ = (Σ xᵢ) / n` of a finite data set (`n = card ι`). -/
noncomputable def calMean (x : ι → ℝ) : ℝ := (∑ i, x i) / Fintype.card ι

/-- Sum of squared deviations `S_xx = Σ (xᵢ − x̄)²`. -/
noncomputable def calSxx (x : ι → ℝ) : ℝ := ∑ i, (x i - calMean x) ^ 2

/-- Sum of cross deviations `S_xy = Σ (xᵢ − x̄)(yᵢ − ȳ)`. -/
noncomputable def calSxy (x y : ι → ℝ) : ℝ := ∑ i, (x i - calMean x) * (y i - calMean y)

/-- Least-squares slope `b̂ = S_xy / S_xx` (the fitted sensitivity). -/
noncomputable def lsSlope (x y : ι → ℝ) : ℝ := calSxy x y / calSxx x

/-- Least-squares intercept `â = ȳ − b̂ x̄`. -/
noncomputable def lsIntercept (x y : ι → ℝ) : ℝ := calMean y - lsSlope x y * calMean x

/-- Residual sum of squares `Σ (yᵢ − (a + b xᵢ))²` of the line `y = a + b x`. -/
def rss (x y : ι → ℝ) (a b : ℝ) : ℝ := ∑ i, (y i - (a + b * x i)) ^ 2

/-- Weight `wᵢ = (xᵢ − x̄) / S_xx` of response `yᵢ` in the slope, `b̂ = Σ wᵢ yᵢ`. -/
noncomputable def slopeWeight (x : ι → ℝ) (i : ι) : ℝ := (x i - calMean x) / calSxx x

/-- If two standards differ, `S_xx > 0`. -/
theorem calSxx_pos {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) : 0 < calSxx x := by
  sorry

/-- The slope is linear in the responses: `b̂ = Σ wᵢ yᵢ`. -/
theorem lsSlope_eq_sum_slopeWeight {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y : ι → ℝ) :
    lsSlope x y = ∑ i, slopeWeight x i * y i := by
  sorry

/-- **Decomposition of the residual sum of squares** about the least-squares line. -/
theorem rss_eq_rss_ls_add {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y : ι → ℝ) (a b : ℝ) :
    rss x y a b = rss x y (lsIntercept x y) (lsSlope x y) +
      ∑ i, ((lsIntercept x y - a) + (lsSlope x y - b) * x i) ^ 2 := by
  sorry

/-- **AN-08.1 · The least-squares line minimises the residual sum of squares.** -/
theorem rss_ls_le {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y : ι → ℝ) (a b : ℝ) :
    rss x y (lsIntercept x y) (lsSlope x y) ≤ rss x y a b := by
  sorry

/-- **AN-08.2 · The minimiser is unique**: every other line has a strictly larger residual
sum of squares. -/
theorem rss_ls_lt {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y : ι → ℝ) {a b : ℝ}
    (hab : (a, b) ≠ (lsIntercept x y, lsSlope x y)) :
    rss x y (lsIntercept x y) (lsSlope x y) < rss x y a b := by
  sorry

/-- **AN-08.3 · Exact data give back the slope**: for `yᵢ = a + b xᵢ`, `b̂ = b`. -/
theorem lsSlope_exact {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (a b : ℝ) :
    lsSlope x (fun i => a + b * x i) = b := by
  sorry

/-- **AN-08.4 · Exact data give back the intercept**: for `yᵢ = a + b xᵢ`, `â = a`. -/
theorem lsIntercept_exact {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (a b : ℝ) :
    lsIntercept x (fun i => a + b * x i) = a := by
  sorry

/-- The slope estimate is additive in the responses: `b̂(y + ε) = b̂(y) + b̂(ε)`. -/
theorem lsSlope_add {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y e : ι → ℝ) :
    lsSlope x (fun i => y i + e i) = lsSlope x y + lsSlope x e := by
  sorry

/-- The intercept estimate is additive in the responses: `â(y + ε) = â(y) + â(ε)`. -/
theorem lsIntercept_add {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y e : ι → ℝ) :
    lsIntercept x (fun i => y i + e i) = lsIntercept x y + lsIntercept x e := by
  sorry

/-- **AN-08.5 · The least-squares slope is unbiased**: with responses `a + b xᵢ + εᵢ` and
integrable mean-zero errors, `E[b̂] = b`. -/
theorem integral_lsSlope {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (a b : ℝ) (ε : ι → Ω → ℝ)
    (hInt : ∀ i, Integrable (ε i) P) (hMean : ∀ i, ∫ ω, ε i ω ∂P = 0) :
    ∫ ω, lsSlope x (fun i => a + b * x i + ε i ω) ∂P = b := by
  sorry

/-- **AN-08.6 · The least-squares intercept is unbiased**: `E[â] = a` under the same
assumptions. -/
theorem integral_lsIntercept {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (a b : ℝ) (ε : ι → Ω → ℝ)
    (hInt : ∀ i, Integrable (ε i) P) (hMean : ∀ i, ∫ ω, ε i ω ∂P = 0) :
    ∫ ω, lsIntercept x (fun i => a + b * x i + ε i ω) ∂P = a := by
  sorry

open ChemPaperLib.AnalyticalChemistry.UncertaintyPropagation in
/-- **AN-08.7 · Slope variance `σ² / S_xx`** as the AN-04 propagated variance
`Σ (wᵢ σ)²` of `b̂ = Σ wᵢ yᵢ` for independent responses of common standard deviation `σ`. -/
theorem propagatedVariance_slopeWeight {n : ℕ} {x : Fin n → ℝ} (hx : ∃ i j, x i ≠ x j) (σ : ℝ) :
    propagatedVariance (slopeWeight x) (fun _ => σ) = σ ^ 2 / calSxx x := by
  sorry

end LeastSquares

section InversePrediction

/-- Inverse prediction `x₀ = (y₀ − a) / b`: the amount read off the line `y = a + b x` for a
response `y₀`. -/
noncomputable def inversePrediction (a b y₀ : ℝ) : ℝ := (y₀ - a) / b

/-- **AN-08.8 · The inverse prediction lies on the line**: `a + b x₀ = y₀` for `b ≠ 0`. -/
theorem inversePrediction_spec {a b : ℝ} (hb : b ≠ 0) (y₀ : ℝ) :
    a + b * inversePrediction a b y₀ = y₀ := by
  sorry

/-- **AN-08.9 · Uniqueness of the inverse prediction**: an amount whose line value is `y₀`
is `(y₀ − a) / b`. -/
theorem eq_inversePrediction {a b x₀ y₀ : ℝ} (hb : b ≠ 0) (h : a + b * x₀ = y₀) :
    x₀ = inversePrediction a b y₀ := by
  sorry

/-- **AN-08.10 · Calibration with exact data recovers the unknown**: inverse prediction
through the fitted line returns `x₀` for the response `a + b x₀`. -/
theorem inversePrediction_ls_exact {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j)
    {a b : ℝ} (hb : b ≠ 0) (x₀ : ℝ) :
    inversePrediction (lsIntercept x (fun i => a + b * x i)) (lsSlope x (fun i => a + b * x i))
      (a + b * x₀) = x₀ := by
  sorry

end InversePrediction

section StandardAddition

variable {ι : Type*} [Fintype ι]

/-- The standard-addition line has slope `k` (the matrix-affected sensitivity). -/
theorem standardAddition_slope {c : ι → ℝ} (hc : ∃ i j, c i ≠ c j) (k cₓ : ℝ) :
    lsSlope c (fun i => k * (cₓ + c i)) = k := by
  sorry

/-- The standard-addition line has intercept `k cₓ`. -/
theorem standardAddition_intercept {c : ι → ℝ} (hc : ∃ i j, c i ≠ c j) (k cₓ : ℝ) :
    lsIntercept c (fun i => k * (cₓ + c i)) = k * cₓ := by
  sorry

/-- **AN-08.11 · Standard addition**: with responses `k (cₓ + cᵢ)` the intercept-to-slope
ratio of the fitted addition line is `cₓ`, for every sensitivity `k ≠ 0`. -/
theorem standardAddition_ratio {c : ι → ℝ} (hc : ∃ i j, c i ≠ c j) {k : ℝ} (hk : k ≠ 0)
    (cₓ : ℝ) :
    lsIntercept c (fun i => k * (cₓ + c i)) / lsSlope c (fun i => k * (cₓ + c i)) = cₓ := by
  sorry

/-- **AN-08.12 · Standard addition, x-intercept**: the addition line crosses zero response
at `−cₓ`. -/
theorem standardAddition_xIntercept {c : ι → ℝ} (hc : ∃ i j, c i ≠ c j) {k : ℝ} (hk : k ≠ 0)
    (cₓ : ℝ) :
    inversePrediction (lsIntercept c (fun i => k * (cₓ + c i)))
      (lsSlope c (fun i => k * (cₓ + c i))) 0 = -cₓ := by
  sorry

end StandardAddition

section Currie

/-- Standard normal distribution function `Φ(z) = P(Z ≤ z)`, `Z ~ N(0, 1)`. -/
noncomputable def stdNormalCDF (z : ℝ) : ℝ := cdf (gaussianReal 0 1) z

/-- Currie's critical level `L_C = z σ₀` (with `z = z₁₋α`). -/
def criticalLevel (z σ₀ : ℝ) : ℝ := z * σ₀

/-- Currie's detection limit `L_D = L_C + z σ_D` (with `z = z₁₋β`). -/
def detectionLimit (L_C z σ_D : ℝ) : ℝ := L_C + z * σ_D

/-- `Φ` is strictly increasing. -/
theorem stdNormalCDF_strictMono : StrictMono stdNormalCDF := by
  sorry

/-- `Φ` is continuous. -/
theorem continuous_stdNormalCDF : Continuous stdNormalCDF := by
  sorry

/-- **AN-08.13 · The standard normal quantile exists and is unique**: for `0 < p < 1`
there is exactly one `z` with `Φ(z) = p`. -/
theorem existsUnique_stdNormalCDF_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃! z, stdNormalCDF z = p := by
  sorry

/-- **AN-08.14 · Currie critical level**: if `Φ(z) = 1 − α`, a blank reading `N(0, σ₀²)`
exceeds `L_C = z σ₀` with probability `α`. -/
theorem falsePositive_eq {α z : ℝ} {σ₀ : ℝ≥0} (hσ : 0 < σ₀) (hz : stdNormalCDF z = 1 - α) :
    (gaussianReal 0 (σ₀ ^ 2)).real (Set.Ioi (criticalLevel z σ₀)) = α := by
  sorry

/-- **AN-08.15 · Currie detection limit**: if `Φ(z) = 1 − β`, a reading `N(L_D, σ_D²)` with
`L_D = L_C + z σ_D` falls at or below `L_C` with probability `β`. -/
theorem falseNegative_eq {β z L_C : ℝ} {σ_D : ℝ≥0} (hσ : 0 < σ_D)
    (hz : stdNormalCDF z = 1 - β) :
    (gaussianReal (detectionLimit L_C z σ_D) (σ_D ^ 2)).real (Set.Iic L_C) = β := by
  sorry

/-- **AN-08.16 · Equal risks and constant σ**: with `z₁₋α = z₁₋β = z` and `σ_D = σ₀`,
`L_D = 2 z σ₀` (`≈ 3.29 σ₀` for `α = β = 0.05`; the numeric value is not formalized). -/
theorem detectionLimit_const_sigma (z σ₀ : ℝ) :
    detectionLimit (criticalLevel z σ₀) z σ₀ = 2 * z * σ₀ := by
  sorry

end Currie

section Propagation

open Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- AN-08.26. Exact propagation of uncertainty for an affine response `c + Σ gᵢ Xᵢ` of
square-integrable inputs: its variance is the covariance quadratic form `Σᵢ Σⱼ gᵢ gⱼ cov(Xᵢ, Xⱼ)`. -/
theorem variance_affine_response {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 P) (c : ℝ) (g : ι → ℝ) :
    Var[fun ω => c + ∑ i, g i * X i ω; P] = ∑ i, ∑ j, g i * g j * cov[X i, X j; P] := by
  sorry

/-- AN-08.27. First-order propagation of uncertainty as a small-noise limit. Inputs `Xᵢ` stay
within `R` of the expansion point `m` (for instance their means) almost surely, and the response
`f` is measurable and differentiable at `m` with derivative `f'`. For the scaled inputs
`m + ε (X − m)` the output variance divided by `ε²` tends, as `ε → 0` with `ε ≠ 0`, to the
gradient quadratic form `Σᵢ Σⱼ ∂ᵢf ∂ⱼf cov(Xᵢ, Xⱼ)`. -/
theorem tendsto_variance_smallNoise {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Ω → ℝ} {m : ι → ℝ} {R : ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) (hBdd : ∀ i, ∀ᵐ ω ∂P, |X i ω - m i| ≤ R)
    {f : (ι → ℝ) → ℝ} {f' : (ι → ℝ) →L[ℝ] ℝ}
    (hMeas : Measurable f) (hf : HasFDerivAt f f' m) :
    Tendsto (fun ε : ℝ => Var[fun ω => f (fun i => m i + ε * (X i ω - m i)); P] / ε ^ 2)
      (𝓝[≠] 0)
      (𝓝 (∑ i, ∑ j, f' (Pi.single i 1) * f' (Pi.single j 1) * cov[X i, X j; P])) := by
  sorry

/-- AN-08.28. Product rule: for independent inputs bounded around non-zero centres `mx`, `my`,
the relative variances add in the small-noise limit,
`Var(xy)/ε² → (mx my)² (Var X / mx² + Var Y / my²)`. -/
theorem tendsto_variance_product {X Y : Ω → ℝ} {mx my R : ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hIndep : IndepFun X Y P)
    (hBddX : ∀ᵐ ω ∂P, |X ω - mx| ≤ R) (hBddY : ∀ᵐ ω ∂P, |Y ω - my| ≤ R)
    (hmx : mx ≠ 0) (hmy : my ≠ 0) :
    Tendsto (fun ε : ℝ =>
        Var[fun ω => (mx + ε * (X ω - mx)) * (my + ε * (Y ω - my)); P] / ε ^ 2) (𝓝[≠] 0)
      (𝓝 ((mx * my) ^ 2 * (Var[X; P] / mx ^ 2 + Var[Y; P] / my ^ 2))) := by
  sorry

/-- AN-08.29. Quotient rule: for independent inputs bounded around non-zero centres `mx`, `my`,
the relative variances add in the small-noise limit,
`Var(x/y)/ε² → (mx/my)² (Var X / mx² + Var Y / my²)`. -/
theorem tendsto_variance_quotient {X Y : Ω → ℝ} {mx my R : ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hIndep : IndepFun X Y P)
    (hBddX : ∀ᵐ ω ∂P, |X ω - mx| ≤ R) (hBddY : ∀ᵐ ω ∂P, |Y ω - my| ≤ R)
    (hmx : mx ≠ 0) (hmy : my ≠ 0) :
    Tendsto (fun ε : ℝ =>
        Var[fun ω => (mx + ε * (X ω - mx)) / (my + ε * (Y ω - my)); P] / ε ^ 2) (𝓝[≠] 0)
      (𝓝 ((mx / my) ^ 2 * (Var[X; P] / mx ^ 2 + Var[Y; P] / my ^ 2))) := by
  sorry

end Propagation

end Coelestis.Analytical
