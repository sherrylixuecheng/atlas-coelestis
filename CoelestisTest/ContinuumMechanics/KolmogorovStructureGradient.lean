import Coelestis.ContinuumMechanics.KolmogorovStructureGradient

set_option autoImplicit false
namespace Coelestis.ContinuumMechanics

open MeasureTheory

/-- A non-constant increment `g s = sin s` (bounds `M = K = 1`) on a one-point ensemble:
the theorem gives `S₂'(r) = 2 sin r cos r` and the envelope `2·M·K = 2`. -/
example (r : ℝ) :
    HasDerivAt (fun s => ∫ _ : Unit, (Real.sin s) ^ 2 ∂Measure.dirac ())
      (∫ _ : Unit, 2 * Real.sin r * Real.cos r ∂Measure.dirac ()) r ∧
    |∫ _ : Unit, 2 * Real.sin r * Real.cos r ∂Measure.dirac ()| ≤ 2 * 1 * 1 :=
  kolmogorov_structure_gradient (Measure.dirac ()) (fun s _ => Real.sin s)
    (fun s _ => Real.cos s) 1 1 r zero_le_one zero_le_one
    (fun _ => aestronglyMeasurable_const) aestronglyMeasurable_const
    (Filter.Eventually.of_forall fun _ s => Real.hasDerivAt_sin s)
    (Filter.Eventually.of_forall fun _ s => Real.abs_sin_le_one s)
    (Filter.Eventually.of_forall fun _ s => Real.abs_cos_le_one s)

end Coelestis.ContinuumMechanics
