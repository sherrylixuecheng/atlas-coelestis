import Coelestis.ContinuumMechanics.StokesCartesianDivergence

set_option autoImplicit false
namespace Coelestis.ContinuumMechanics

example : stokesCartesianRadius (fun _ => 0) = 0 := by simp [stokesCartesianRadius]

example (x : Fin 3 → ℝ) :
    stokesCartesianVelocity (fun _ => 0) (fun _ => 0) (fun _ => 1) x 0 = 0 := by
  simp [stokesCartesianVelocity]

end Coelestis.ContinuumMechanics
