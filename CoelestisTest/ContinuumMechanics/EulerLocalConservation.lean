import Coelestis.ContinuumMechanics.EulerLocalConservation

/-! # Local Euler conservation tests (FL-03) -/

open _root_.ContinuumMechanics.Fluids _root_.ContinuumMechanics.Korn

namespace Coelestis.ContinuumMechanics

private theorem constantEuler :
    IsIncompressibleEuler 1 (fun _ (_ : Fin 2 → ℝ) => fun _ : Fin 2 => 1)
      (fun _ _ => 2) (fun _ _ => 0) := by
  constructor
  · intro t x
    ext j
    simp [accel, matDeriv, dt, grad, _root_.ContinuumMechanics.Korn.pd]
  · intro t x
    simp [divergence, _root_.ContinuumMechanics.Korn.pd]

example :
    dt (fun _ y => 1 * kinetic (fun _ : Fin 2 → ℝ => fun _ : Fin 2 => 1) y) 0 0 +
      divergence (fun y _ =>
        (1 * kinetic (fun _ : Fin 2 → ℝ => fun _ : Fin 2 => 1) y + 2) * (1 : ℝ)) 0 = 0 := by
  exact euler_local_kinetic_energy constantEuler 0 0
    (differentiableAt_const (fun _ : Fin 2 => (1 : ℝ))) (differentiableAt_const 2)
    (fun _ => differentiableAt_const 1)

end Coelestis.ContinuumMechanics
