import Coelestis.Electromagnetism.KirchhoffInitialVelocity

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open WaveEquation.Kirchhoff

example (x : Space 3) : HasDerivAt (fun t : ℝ => wavePropagator 2 t (fun _ => 1) x) 1 0 :=
  kirchhoff_propagator_initial_velocity 2 (fun _ => 1) continuous_const x

example (x : Space 3) : wavePropagator 2 0 (fun _ => 1) x = 0 :=
  wavePropagator_zero _ _ _

end Coelestis.Electromagnetism
