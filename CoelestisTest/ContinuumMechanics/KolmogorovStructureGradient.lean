import Coelestis.ContinuumMechanics.KolmogorovStructureGradient

set_option autoImplicit false
namespace Coelestis.ContinuumMechanics

open MeasureTheory

example : (∫ _ : Unit, (0 : ℝ) ∂Measure.dirac ()) = 0 := by simp

example (r : ℝ) : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 r := hasDerivAt_const _ _

end Coelestis.ContinuumMechanics
