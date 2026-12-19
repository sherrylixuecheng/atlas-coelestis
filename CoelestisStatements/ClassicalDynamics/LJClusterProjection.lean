import Conjectures.LJ8GlobalMin.LJ8RigidityUniqueness

/-!
# MD-10 · Projected-force separation for the spatial LJ8 cluster

In reduced units with unit equilibrium distance and unit well depth, every global
minimizer among collision-free eight-particle configurations in three dimensions
has all pair distances strictly above 0.872. On an assumed short edge, the two
endpoint stationarity equations allow a smaller projection factor for attractions.
A quadratic bound on the projected terms uses the previous separation bound on
the repulsive branch. The summed bound then uses the energy and dilation virial.
The claim is conditional on global minimization.

Local formalization: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open LJ8SoundnessKernel

/-- Global LJ8 minimizers have every pair distance strictly above 0.872. -/
theorem lj8_global_minimizer_separation_projection (X : Config 8)
    (hmin : LJ8RigidityUniqueness.globalMinimizer X) :
    ∀ i j, i ≠ j → (109 / 125 : ℝ) ^ 2 < sqDist X i j := by
  sorry

end Coelestis.ClassicalDynamics
