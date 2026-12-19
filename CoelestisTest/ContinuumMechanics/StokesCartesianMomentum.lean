import Coelestis.ContinuumMechanics.StokesCartesianMomentum

/-! A constant pressure coefficient differentiates to the stream direction. -/

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics

open Coelestis.ContinuumMechanics

example (e x : Fin 3 → ℝ) (i : Fin 3) (hr : 0 < stokesCartesianRadius x) :
    stokesPartial (fun y => ∑ j, e j * y j) i x = e i := by
  simpa using stokes_cartesian_pressure_gradient (fun _ => 1) e x i hr
    (differentiableAt_const _)

end CoelestisTest.ContinuumMechanics
