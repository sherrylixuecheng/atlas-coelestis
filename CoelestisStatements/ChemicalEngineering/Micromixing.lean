import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Distributions.Exponential

/-!
# Segregated flow and maximum mixedness with an exponential RTD (CE-08)

An isothermal, steady, constant-density model tracks one species with scalar rate law `rate`.
The residence time has an exponential distribution with hazard `hazard > 0`, the inverse mean
residence time. The segregated
outlet averages the batch profile over that distribution. For this RTD the constant
maximum-mixedness solution satisfies the perfectly mixed CSTR balance
`hazard * (cIn - cMixed) = rate cMixed`.

An integrating factor gives the segregated balance. Integral Jensen and the strictly increasing
CSTR balance map `c ↦ hazard * c + rate c` compare the resulting outlet conversions.
The comparison concerns these two models with this RTD. Its hazard sets the residence-time
scale, not a mixing-time scale; no ordering between mixing and reaction times is assumed. It
assumes a batch profile and a CSTR equilibrium, and does not characterize arbitrary micromixing
or solve the maximum-mixedness boundary-value problem for a general RTD. It does not formalize
Danckwerts' concentration-variance intensity of segregation, an age-variance degree-of-mixing
index, or a mixing/segregation time scale.
-/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Coelestis.ChemicalEngineering

/-- Fractional conversion of a positive feed concentration. -/
noncomputable def micromixingConversion (cIn cOut : ℝ) : ℝ :=
  (cIn - cOut) / cIn

/-- Integrating the batch equation against the exponential survival yields the
segregated-flow balance. -/
theorem segregated_exponential_balance {hazard cIn : ℝ} (hHazard : 0 < hazard)
    {batch rate : ℝ → ℝ} (hInit : batch 0 = cIn)
    (hBatch : ∀ t ∈ Ici (0 : ℝ), HasDerivAt batch (-rate (batch t)) t)
    (hDecay : Tendsto (fun t => Real.exp (-(hazard * t)) * batch t) atTop (𝓝 0))
    (hConcInt : Integrable batch (expMeasure hazard))
    (hRateInt : Integrable (fun t => rate (batch t)) (expMeasure hazard)) :
    hazard * (cIn - ∫ t, batch t ∂expMeasure hazard) =
      ∫ t, rate (batch t) ∂expMeasure hazard := by
  sorry

/-- Convex rate laws favor segregation; concave rate laws favor maximum
mixedness. A rate law linear in concentration gives equality. -/
theorem exponential_micromixing_comparison {hazard cIn cMixed : ℝ} (hHazard : 0 < hazard)
    (hIn : 0 < cIn) {batch rate : ℝ → ℝ}
    (hInit : batch 0 = cIn)
    (hBatch : ∀ t ∈ Ici (0 : ℝ), HasDerivAt batch (-rate (batch t)) t)
    (hDecay : Tendsto (fun t => Real.exp (-(hazard * t)) * batch t) atTop (𝓝 0))
    (hConcInt : Integrable batch (expMeasure hazard))
    (hRateInt : Integrable (fun t => rate (batch t)) (expMeasure hazard))
    (hBatchRange : ∀ᵐ t ∂expMeasure hazard, batch t ∈ Icc 0 cIn)
    (hMixedRange : cMixed ∈ Icc 0 cIn)
    (hContinuous : ContinuousOn rate (Icc 0 cIn))
    (hBalanceMono : StrictMonoOn (fun c => hazard * c + rate c) (Icc 0 cIn))
    (hMixedBalance : hazard * (cIn - cMixed) = rate cMixed) :
    let xSeg := micromixingConversion cIn (∫ t, batch t ∂expMeasure hazard)
    let xMixed := micromixingConversion cIn cMixed
    (ConvexOn ℝ (Icc 0 cIn) rate → xMixed ≤ xSeg) ∧
    (ConcaveOn ℝ (Icc 0 cIn) rate → xSeg ≤ xMixed) ∧
    ((∃ k : ℝ, ∀ c ∈ Icc 0 cIn, rate c = k * c) → xSeg = xMixed) := by
  sorry

end Coelestis.ChemicalEngineering
