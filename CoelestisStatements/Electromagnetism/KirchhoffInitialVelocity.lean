import PhyslibAlpha.ClassicalFieldTheory.WaveEquation.Kirchhoff.Propagator
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Initial velocity of the Kirchhoff propagator (EL-52)

For continuous initial velocity, the spherical average is continuous at
radius zero and equals the initial velocity there. The real time derivative
of the sine propagator at zero is therefore the given initial velocity,
without differentiating the initial datum in space.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open WaveEquation.Kirchhoff MeasureTheory Sphere3 Filter Set
open scoped Topology

/-- The three-dimensional Kirchhoff operator recovers continuous initial velocity pointwise. -/
theorem kirchhoff_propagator_initial_velocity (c : ℝ) (f : Space 3 → ℂ)
    (hf : Continuous f) (x : Space 3) :
    HasDerivAt (fun t : ℝ => wavePropagator c t f x) (f x) 0 := by
  sorry

end Coelestis.Electromagnetism
