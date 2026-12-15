import BoltzmannGaussian.PaperAFinalApplication
import BoltzmannGaussian.PositiveMeasureNeighborhood

/-!
# Paper A public positive-measure endpoint

This module assembles the actual prepared datum and raw cutoff mild lower bound
with the separately verified continuous-gap/positive-measure bridge. Continuity
is explicit: no almost-everywhere identity is evaluated at an arbitrary point.
-/

open MeasureTheory
open intervalIntegral
open scoped ENNReal
noncomputable section
namespace BoltzmannGaussian

/-- Public Paper A representative-to-a.e. endpoint. A strict characteristic
lower gap for the exact intended datum, together with continuity of the selected
mild representative and proposed envelope at the displayed time, rules out the
proposed upper bound almost everywhere. It also supplies a positive-measure
ball and a genuine phase-space `L∞` lower bound for their difference. -/
theorem paperAIntendedPreparedDatum_cutoffMildPositiveMeasureEndpoint
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μx : Measure X) [μx.IsOpenPosMeasure] [SFinite μx]
    {μω : Measure Direction3} {γ : ℝ} {β : Direction3 → ℝ}
    (H : CutoffBoltzmannMildSolution X volume μω γ β)
    {J : ℕ} {δ c AG : ℝ}
    {M G Φ : X → Velocity3 → ℝ}
    {Fcoeff : Fin J → X → Velocity3 → ℝ}
    (hinitial : H.initial =
      paperAIntendedPreparedPhaseDatum δ c AG M G Φ Fcoeff)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) H.lifespan)
    {x0 : X} {v0 : Velocity3}
    {target : X → Velocity3 → ℝ}
    (hsolutionContinuous : Continuous
      (fun z : X × Velocity3 => H.solution t z.1 z.2))
    (htargetContinuous : Continuous
      (fun z : X × Velocity3 => target z.1 z.2))
    (hstrict : target x0 v0 <
      paperAIntendedPreparedPhaseDatum δ c AG M G Φ Fcoeff
          (H.backward t x0 v0) v0 *
        Real.exp (-(∫ s in 0..t,
          rawNonlinearFrequency volume μω γ β
            (H.solution s (H.backward (t - s) x0 v0)) v0) / H.delta)) :
    (¬ ∀ᵐ z ∂(μx.prod volume),
      H.solution t z.1 z.2 ≤ target z.1 z.2) ∧
    ∃ r : ℝ, 0 < r ∧
      (μx.prod volume) (Metric.ball (x0, v0) r) ≠ 0 ∧
      (∀ z ∈ Metric.ball (x0, v0) r,
        (H.solution t x0 v0 - target x0 v0) / 2 <
          H.solution t z.1 z.2 - target z.1 z.2) ∧
      ENNReal.ofReal ((H.solution t x0 v0 - target x0 v0) / 2) ≤
        eLpNorm (fun z : X × Velocity3 =>
          H.solution t z.1 z.2 - target z.1 z.2) ∞ (μx.prod volume) := by
  have hlower := H.toRepresentative.lower ht x0 v0
  have hlower' :
      paperAIntendedPreparedPhaseDatum δ c AG M G Φ Fcoeff
          (H.backward t x0 v0) v0 *
        Real.exp (-(∫ s in 0..t,
          rawNonlinearFrequency volume μω γ β
            (H.solution s (H.backward (t - s) x0 v0)) v0) / H.delta) ≤
        H.solution t x0 v0 := by
    simpa [CutoffBoltzmannMildSolution.toRepresentative, hinitial] using hlower
  have hgap : target x0 v0 < H.solution t x0 v0 := hstrict.trans_le hlower'
  constructor
  · exact not_ae_le_of_continuous_strictGap (μx.prod volume)
      hsolutionContinuous htargetContinuous (x0 := (x0, v0)) hgap
  · exact exists_positiveMeasureBall_and_eLpNorm_top_lower_of_continuous_strictGap
      (μx.prod volume) hsolutionContinuous htargetContinuous
      (x0 := (x0, v0)) hgap

/-- Quantitative public Paper A endpoint. Global Lipschitz bounds on the chosen
solution and target representatives turn the displayed characteristic gap into
an explicit positive phase-space radius, while retaining the a.e. contradiction
and genuine phase-space `L∞` lower bound. -/
theorem paperAIntendedPreparedDatum_cutoffMildQuantitativeLipschitzEndpoint
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μx : Measure X) [μx.IsOpenPosMeasure] [SFinite μx]
    {μω : Measure Direction3} {γ : ℝ} {β : Direction3 → ℝ}
    (H : CutoffBoltzmannMildSolution X volume μω γ β)
    {J : ℕ} {δ c AG : ℝ}
    {M G Φ : X → Velocity3 → ℝ}
    {Fcoeff : Fin J → X → Velocity3 → ℝ}
    (hinitial : H.initial =
      paperAIntendedPreparedPhaseDatum δ c AG M G Φ Fcoeff)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) H.lifespan)
    {x0 : X} {v0 : Velocity3}
    {target : X → Velocity3 → ℝ}
    {Ksolution Ktarget : NNReal}
    (hsolutionLipschitz : LipschitzWith Ksolution
      (fun z : X × Velocity3 => H.solution t z.1 z.2))
    (htargetLipschitz : LipschitzWith Ktarget
      (fun z : X × Velocity3 => target z.1 z.2))
    (hstrict : target x0 v0 <
      paperAIntendedPreparedPhaseDatum δ c AG M G Φ Fcoeff
          (H.backward t x0 v0) v0 *
        Real.exp (-(∫ s in 0..t,
          rawNonlinearFrequency volume μω γ β
            (H.solution s (H.backward (t - s) x0 v0)) v0) / H.delta)) :
    let gap :=
      paperAIntendedPreparedPhaseDatum δ c AG M G Φ Fcoeff
          (H.backward t x0 v0) v0 *
        Real.exp (-(∫ s in 0..t,
          rawNonlinearFrequency volume μω γ β
            (H.solution s (H.backward (t - s) x0 v0)) v0) / H.delta) -
        target x0 v0
    let r := gap / (2 * ((Ksolution : ℝ) + (Ktarget : ℝ) + 1))
    (¬ ∀ᵐ z ∂(μx.prod volume),
      H.solution t z.1 z.2 ≤ target z.1 z.2) ∧
    0 < r ∧ (μx.prod volume) (Metric.ball (x0, v0) r) ≠ 0 ∧
      (∀ z ∈ Metric.ball (x0, v0) r,
        gap / 2 < H.solution t z.1 z.2 - target z.1 z.2) ∧
      ENNReal.ofReal (gap / 2) ≤
        eLpNorm (fun z : X × Velocity3 =>
          H.solution t z.1 z.2 - target z.1 z.2) ∞ (μx.prod volume) := by
  dsimp only
  let lower :=
    paperAIntendedPreparedPhaseDatum δ c AG M G Φ Fcoeff
        (H.backward t x0 v0) v0 *
      Real.exp (-(∫ s in 0..t,
        rawNonlinearFrequency volume μω γ β
          (H.solution s (H.backward (t - s) x0 v0)) v0) / H.delta)
  let gap := lower - target x0 v0
  have hlower := H.toRepresentative.lower ht x0 v0
  have hlower' : lower ≤ H.solution t x0 v0 := by
    simpa [lower, CutoffBoltzmannMildSolution.toRepresentative, hinitial] using hlower
  have hgapPos : 0 < gap := by
    dsimp [gap, lower]
    linarith
  have hgapLower : gap ≤ H.solution t x0 v0 - target x0 v0 := by
    dsimp [gap]
    linarith
  have hstrictSolution : target x0 v0 < H.solution t x0 v0 := by
    linarith
  refine ⟨not_ae_le_of_continuous_strictGap (μx.prod volume)
      hsolutionLipschitz.continuous htargetLipschitz.continuous
      (x0 := (x0, v0)) hstrictSolution, ?_⟩
  simpa [gap, lower] using
    (quantitative_positiveMeasureBall_and_eLpNorm_top_lower_of_lipschitzGap
      (μx.prod volume) hsolutionLipschitz htargetLipschitz
      (x0 := (x0, v0)) hgapPos hgapLower)

end BoltzmannGaussian
