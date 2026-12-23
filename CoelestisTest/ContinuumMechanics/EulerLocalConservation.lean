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

namespace EuTest
open Coelestis.ContinuumMechanics
open _root_.ContinuumMechanics.Fluids _root_.ContinuumMechanics.Korn

/-- Steady plane shear v = (x₂, 0) with constant pressure 2. -/
private def shear : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ y i => if i = 0 then y 1 else 0

private theorem shearEuler : IsIncompressibleEuler 1 shear (fun _ _ => 2) (fun _ _ => 0) := by
  constructor
  · intro t x
    ext i
    fin_cases i <;>
      simp [accel, matDeriv, dt, grad, pd, shear, (hasFDerivAt_apply _ x).fderiv,
        Pi.single_apply]
  · intro t x
    simp [divergence, shear, Fin.sum_univ_two, pd, (hasFDerivAt_apply _ x).fderiv]

example : dt (fun s y => 1 * kinetic (shear s) y) 0 ![0, 3] +
    divergence (fun y j => (1 * kinetic (shear 0) y + 2) * shear 0 y j) ![0, 3] = 0 :=
  euler_local_kinetic_energy shearEuler 0 ![0, 3]
    (differentiableAt_pi.2 fun i => by
      by_cases h : i = 0 <;> simp [shear, h] <;> fun_prop)
    (differentiableAt_const 2) (fun _ => differentiableAt_const _)

-- Known answer: kinetic energy density |v|²/2 = 3²/2 at x = (0, 3).
example : kinetic (shear 0) ![0, 3] = 9 / 2 := by
  simp [kinetic, shear, dotProduct]
  norm_num

end EuTest
