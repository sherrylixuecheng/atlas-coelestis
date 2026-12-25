import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import ChemPaperLib.ChemicalEngineering.Reactors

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

The batch profile itself is linked to the ideal-reactor design integral of CE-01: a batch
trajectory `c' = -r(c)` with a continuous positive rate along it reaches `c(t)` after exactly
`t = ∫_{c(t)}^{c(0)} dc / r(c)`, the upstream plug-flow space time `tauPFR` (substitution
`u = c(s)` in `∫_0^t 1 ds`).
-/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Coelestis.ChemicalEngineering

/-- Fractional conversion of a positive feed concentration. -/
noncomputable def micromixingConversion (cIn cOut : ℝ) : ℝ :=
  (cIn - cOut) / cIn

private theorem exponential_weight_indicator {hazard : ℝ} (hHazard : 0 < hazard) (f : ℝ → ℝ) :
    (fun t => (exponentialPDF hazard t).toReal • f t) =
      (Ici (0 : ℝ)).indicator (fun t => hazard * Real.exp (-(hazard * t)) * f t) := by
  funext t
  by_cases ht : 0 ≤ t
  · rw [exponentialPDF_of_nonneg ht, ENNReal.toReal_ofReal (by positivity),
      indicator_of_mem ht, smul_eq_mul]
  · rw [exponentialPDF_of_neg (lt_of_not_ge ht), ENNReal.toReal_zero, zero_smul,
      indicator_of_notMem ht]

private theorem exponential_weight_integral {hazard : ℝ} (hHazard : 0 < hazard) (f : ℝ → ℝ) :
    (∫ t, f t ∂expMeasure hazard) =
      ∫ t in Ioi (0 : ℝ), hazard * Real.exp (-(hazard * t)) * f t := by
  change (∫ t, f t ∂volume.withDensity (exponentialPDF hazard)) = _
  rw [integral_withDensity_eq_integral_toReal_smul (show Measurable (exponentialPDF hazard) from
      (measurable_exponentialPDFReal hazard).ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    exponential_weight_indicator hHazard, integral_indicator measurableSet_Ici,
    integral_Ici_eq_integral_Ioi]

private theorem exponential_weight_integrable {hazard : ℝ} (hHazard : 0 < hazard) {f : ℝ → ℝ}
    (hf : Integrable f (expMeasure hazard)) :
    IntegrableOn (fun t => hazard * Real.exp (-(hazard * t)) * f t) (Ioi (0 : ℝ)) := by
  change Integrable f (volume.withDensity (exponentialPDF hazard)) at hf
  rw [integrable_withDensity_iff_integrable_smul' (show Measurable (exponentialPDF hazard) from
      (measurable_exponentialPDFReal hazard).ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), exponential_weight_indicator hHazard,
    integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi] at hf
  exact hf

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
  let B : ℝ → ℝ := fun t => hazard * Real.exp (-(hazard * t)) * batch t
  let R : ℝ → ℝ := fun t => hazard * Real.exp (-(hazard * t)) * rate (batch t)
  have hB : IntegrableOn B (Ioi (0 : ℝ)) := exponential_weight_integrable hHazard hConcInt
  have hR : IntegrableOn R (Ioi (0 : ℝ)) := exponential_weight_integrable hHazard hRateInt
  have hDeriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt B (-hazard * B t - R t) t := by
    intro t ht
    have he := (((hasDerivAt_id t).const_mul hazard).neg.exp).const_mul hazard
    have hp := he.mul (hBatch t ht)
    convert hp using 1
    · rfl
    · simp [B, R, id]
      ring
  have hLimit : Tendsto B atTop (𝓝 0) := by
    convert hDecay.const_mul hazard using 1 <;> simp [B, mul_assoc]
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' hDeriv ((hB.const_mul (-hazard)).sub hR) hLimit
  change (∫ t in Ioi (0 : ℝ), -hazard * B t - R t) = 0 - B 0 at hFTC
  rw [integral_sub (hB.const_mul (-hazard)) hR, integral_const_mul] at hFTC
  have hB0 : B 0 = hazard * cIn := by simp [B, hInit]
  rw [hB0] at hFTC
  rw [exponential_weight_integral hHazard, exponential_weight_integral hHazard]
  change hazard * (cIn - ∫ t in Ioi (0 : ℝ), B t) = ∫ t in Ioi (0 : ℝ), R t
  linarith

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
  let : IsProbabilityMeasure (expMeasure hazard) := isProbabilityMeasure_expMeasure hHazard
  let cSeg := ∫ t, batch t ∂expMeasure hazard
  have hSegRange : cSeg ∈ Icc 0 cIn := by
    constructor
    · exact integral_nonneg_of_ae (hBatchRange.mono fun _ ht => ht.1)
    · simpa [cSeg] using integral_mono_ae hConcInt
        (integrable_const (μ := expMeasure hazard) cIn) (hBatchRange.mono fun _ ht => ht.2)
  have hSeg := segregated_exponential_balance hHazard hInit hBatch hDecay hConcInt hRateInt
  change hazard * (cIn - cSeg) = ∫ t, rate (batch t) ∂expMeasure hazard at hSeg
  have hConvex : ConvexOn ℝ (Icc 0 cIn) rate →
      micromixingConversion cIn cMixed ≤ micromixingConversion cIn cSeg := by
    intro h
    have hj := h.map_integral_le hContinuous isClosed_Icc hBatchRange hConcInt hRateInt
    change rate cSeg ≤ ∫ t, rate (batch t) ∂expMeasure hazard at hj
    have hm : (fun c => hazard * c + rate c) cSeg ≤ (fun c => hazard * c + rate c) cMixed := by
      dsimp
      linarith
    have hc := (hBalanceMono.le_iff_le hSegRange hMixedRange).mp hm
    exact div_le_div_of_nonneg_right (sub_le_sub_left hc _) hIn.le
  have hConcave : ConcaveOn ℝ (Icc 0 cIn) rate →
      micromixingConversion cIn cSeg ≤ micromixingConversion cIn cMixed := by
    intro h
    have hj := h.le_map_integral hContinuous isClosed_Icc hBatchRange hConcInt hRateInt
    change (∫ t, rate (batch t) ∂expMeasure hazard) ≤ rate cSeg at hj
    have hm : (fun c => hazard * c + rate c) cMixed ≤ (fun c => hazard * c + rate c) cSeg := by
      dsimp
      linarith
    have hc := (hBalanceMono.le_iff_le hMixedRange hSegRange).mp hm
    exact div_le_div_of_nonneg_right (sub_le_sub_left hc _) hIn.le
  refine ⟨hConvex, hConcave, ?_⟩
  rintro ⟨k, hk⟩
  have hMean : (∫ t, rate (batch t) ∂expMeasure hazard) = k * cSeg := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hBatchRange.mono fun _ ht => hk _ ht)
  have hm : (fun c => hazard * c + rate c) cSeg = (fun c => hazard * c + rate c) cMixed := by
    dsimp
    rw [hk _ hSegRange, hk _ hMixedRange]
    linarith [hk _ hMixedRange]
  change micromixingConversion cIn cSeg = micromixingConversion cIn cMixed
  rw [hBalanceMono.injOn hSegRange hMixedRange hm]

/-- A batch reactor obeying `c' = -r(c)` from `c(0)` reaches `c(t)` after exactly the
plug-flow space-time integral `t = ∫_{c(t)}^{c(0)} dc / r(c)` (CE-08.3, for CE-01). -/
theorem batch_time_eq_tauPFR {rate batch : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hBatch : ∀ s ∈ Icc 0 t, HasDerivAt batch (-rate (batch s)) s)
    (hRate : ContinuousOn rate (batch '' Icc 0 t))
    (hPos : ∀ s ∈ Icc 0 t, 0 < rate (batch s)) :
    t = ChemPaperLib.ChemicalEngineering.Reactors.tauPFR rate (batch t) (batch 0) := by
  have hI : uIcc (0 : ℝ) t = Icc 0 t := uIcc_of_le ht
  have hDeriv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt batch (-rate (batch s)) s := by
    rw [hI]
    exact hBatch
  have hCont : ContinuousOn batch (Icc 0 t) :=
    fun s hs => (hBatch s hs).continuousAt.continuousWithinAt
  have hDerivCont : ContinuousOn (fun s => -rate (batch s)) (uIcc 0 t) := by
    rw [hI]
    exact (hRate.comp hCont (mapsTo_image batch _)).neg
  have hNe : ∀ c ∈ batch '' Icc 0 t, rate c ≠ 0 := by
    rintro _ ⟨s, hs, rfl⟩
    exact (hPos s hs).ne'
  have hg : ContinuousOn (fun c => -(rate c)⁻¹) (batch '' uIcc 0 t) := by
    rw [hI]
    exact (hRate.inv₀ hNe).neg
  have h := intervalIntegral.integral_comp_mul_deriv' hDeriv hDerivCont hg
  have hOne : ∀ s ∈ uIcc (0 : ℝ) t,
      ((fun c => -(rate c)⁻¹) ∘ batch) s * -rate (batch s) = 1 := by
    intro s hs
    rw [hI] at hs
    simp [Function.comp, (hPos s hs).ne']
  rw [intervalIntegral.integral_congr hOne] at h
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h
  have hSymm : (∫ c in batch 0..batch t, -(rate c)⁻¹) = ∫ c in batch t..batch 0, (rate c)⁻¹ := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm (batch t) (batch 0), neg_neg]
  rw [ChemPaperLib.ChemicalEngineering.Reactors.tauPFR, ← hSymm]
  exact h

end Coelestis.ChemicalEngineering
