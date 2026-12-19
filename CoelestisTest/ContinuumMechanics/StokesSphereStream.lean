import Coelestis.ContinuumMechanics.StokesSphereStream

namespace Coelestis.ContinuumMechanics

example : stokesSphereStream 1 1 2 = 5 / 8 := by
  norm_num [stokesSphereStream]

example :
    stokesSphereStream 1 1 1 = 0 ∧ deriv (stokesSphereStream 1 1) 1 = 0 ∧
      stokesRadialOp (stokesRadialOp (stokesSphereStream 1 1)) 2 = 0 := by
  obtain ⟨hvalue, hderiv, hop⟩ := stokes_sphere_stream_solves (a := 1) one_pos 1
  exact ⟨hvalue, hderiv, hop 2 (by norm_num)⟩

example :
    -deriv (stokesSphereStream 1 1) 2 * Real.sin (Real.pi / 2) / 2 = -(19 / 32) := by
  rw [stokes_sphere_stream_tangential_velocity (by norm_num)]
  norm_num [stokesTangentialVelocity]

end Coelestis.ContinuumMechanics
