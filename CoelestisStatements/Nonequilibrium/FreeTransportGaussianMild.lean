import BoltzmannGaussian.PaperAPublicEndpoint
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# NE-22 · Inhomogeneous Maxwell molecules and the frozen initial envelope

An initially spatial and velocity Gaussian on ℝ³ × ℝ³ evolves by free transport.
At each position and time its exponent is a linear combination of collision
invariants, so the raw gain exactly balances the raw loss. With Lebesgue velocities,
a finite nonzero angular measure, and the unit Maxwell-molecule kernel, the
collision frequency is positive and bounded. The balance and the variable-rate
integrating factor give an actual cutoff mild solution on every finite lifespan.

At any positive time, use a sufficiently fast particle along x = tv. Even its
attenuated initial contribution exceeds the frozen initial envelope there. The
actual continuous representatives then give a positive-measure strict gap and an
essential-supremum lower bound. The general prepared datum of Paper A is outside
this explicit Gaussian setting.

Catalogue id: NE-22. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Coelestis.Nonequilibrium

open BoltzmannGaussian

/-- The freely transported spatial and velocity Gaussian on phase space. -/
def freeTransportGaussian (a b t : ℝ) (x v : Velocity3) : ℝ :=
  Real.exp (-a * ‖x - t • v‖ ^ 2 - b * ‖v‖ ^ 2)

/-- A uniform bound on the unit Maxwell-molecule collision frequency. -/
def freeTransportGaussianFrequencyCap (μω : Measure Direction3) (b : ℝ) : ℝ :=
  ∫ p : Velocity3 × Direction3, Real.exp (-b * ‖p.1‖ ^ 2) ∂(volume.prod μω)

/-- Momentum and kinetic energy conservation give pointwise detailed balance. -/
theorem free_transport_gaussian_detailed_balance (a b t : ℝ) (x v w : Velocity3)
    (ω : Direction3) :
    freeTransportGaussian a b t x (postVelocity v w ω) *
      freeTransportGaussian a b t x (postPartnerVelocity v w ω) =
      freeTransportGaussian a b t x v * freeTransportGaussian a b t x w := by
  sorry

/-- The actual cutoff gain and frequency have exact balance, a positive bounded
frequency and a jointly continuous frequency at fixed test velocity. -/
theorem free_transport_gaussian_collision (μω : Measure Direction3) [IsFiniteMeasure μω]
    (hμ : μω ≠ 0) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∀ t x v, rawNonlinearGainOperator volume μω 0 (fun _ => 1)
      (freeTransportGaussian a b t x) v =
      freeTransportGaussian a b t x v *
        rawNonlinearFrequency volume μω 0 (fun _ => 1) (freeTransportGaussian a b t x) v) ∧
    (∀ t x v, 0 < rawNonlinearFrequency volume μω 0 (fun _ => 1)
      (freeTransportGaussian a b t x) v ∧
      rawNonlinearFrequency volume μω 0 (fun _ => 1) (freeTransportGaussian a b t x) v ≤
        freeTransportGaussianFrequencyCap μω b) ∧
    (∀ v, Continuous (fun z : ℝ × Velocity3 =>
      rawNonlinearFrequency volume μω 0 (fun _ => 1)
        (freeTransportGaussian a b z.1 z.2) v)) := by
  sorry

/-- Construct an actual inhomogeneous cutoff mild solution along free transport. -/
theorem free_transport_gaussian_mild_solution (μω : Measure Direction3) [IsFiniteMeasure μω]
    (hμ : μω ≠ 0) (a b δ T : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (hT : 0 < T) :
    ∃ H : CutoffBoltzmannMildSolution Velocity3 volume μω 0 (fun _ => 1),
      H.delta = δ ∧ H.lifespan = T ∧ H.backward = (fun t x v => x - t • v) ∧
      H.initial = freeTransportGaussian a b 0 ∧ H.solution = freeTransportGaussian a b := by
  sorry

/-- At positive times the retained-initial contribution alone defeats the frozen
initial envelope on a positive-measure neighborhood for an explicit Gaussian solution. -/
theorem free_transport_gaussian_frozen_envelope_obstruction
    (μω : Measure Direction3) [IsFiniteMeasure μω] (hμ : μω ≠ 0)
    (a b δ T t : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (ht : 0 < t) (htT : t ≤ T) :
    ∃ H : CutoffBoltzmannMildSolution Velocity3 volume μω 0 (fun _ => 1),
      H.delta = δ ∧ H.lifespan = T ∧ H.backward = (fun s x v => x - s • v) ∧
      H.initial = freeTransportGaussian a b 0 ∧ H.solution = freeTransportGaussian a b ∧
      ∃ v : Velocity3,
        let x := t • v
        let μ : Measure (Velocity3 × Velocity3) := volume.prod volume
        H.initial x v <
          H.initial (H.backward t x v) v *
            Real.exp (-(∫ s in 0..t,
              cutoffBoltzmannCharacteristicFrequency volume μω 0 (fun _ => 1)
                H.backward H.solution t s x v) / H.delta) ∧
        (¬ ∀ᵐ z ∂μ, H.solution t z.1 z.2 ≤ H.initial z.1 z.2) ∧
        ∃ r : ℝ, 0 < r ∧ μ (Metric.ball (x, v) r) ≠ 0 ∧
          (∀ z ∈ Metric.ball (x, v) r, (H.solution t x v - H.initial x v) / 2 <
            H.solution t z.1 z.2 - H.initial z.1 z.2) ∧
          ENNReal.ofReal ((H.solution t x v - H.initial x v) / 2) ≤
            eLpNorm (fun z : Velocity3 × Velocity3 => H.solution t z.1 z.2 - H.initial z.1 z.2) ∞ μ := by
  sorry

end Coelestis.Nonequilibrium
