import CoelestisStatements.Electromagnetism.LienardWiechertFields
import Mathlib.Tactic

/-!
# EL-14 stationary-charge check

For a stationary source at the origin the electric field at unit distance is
the Coulomb field, and the magnetic field vanishes at every time.
-/

set_option autoImplicit false

open scoped Matrix

namespace CoelestisTest.Electromagnetism

open Coelestis.Electromagnetism

private def stationary (_ : ℝ) : EuclideanSpace ℝ (Fin 3) := 0

private noncomputable def observer : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 1

example (t q : ℝ) :
    lwElectricField stationary observer 1 1 q t = (q / (4 * Real.pi)) • observer ∧
      lwMagneticField stationary observer 1 1 q t = 0 := by
  have hNorm : ‖observer‖ = 1 := by simp [observer, PiLp.norm_single]
  have hLip : LipschitzWith 0 stationary := by
    exact LipschitzWith.const 0
  have hOff : observer ≠ stationary (lwRetardedTime stationary observer 1 t) := by
    intro h
    rw [h] at hNorm
    norm_num [stationary] at hNorm
  have hVelocity : deriv stationary = fun _ => 0 := by
    change deriv (fun _ : ℝ => (0 : EuclideanSpace ℝ (Fin 3))) = _
    exact deriv_const' (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin 3))
  have hAcceleration : deriv (deriv stationary) = fun _ => 0 := by
    rw [hVelocity]
    exact deriv_const' (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin 3))
  have h := lw_electric_magnetic_fields stationary observer (c := 1) (ε₀ := 1) (k := 0) (t := t)
    q (by norm_num) (by norm_num) (by norm_num) hLip (differentiable_const _)
    (by rw [hVelocity]; exact differentiableAt_const _) hOff
  have hCrossZero (u : EuclideanSpace ℝ (Fin 3)) : lwCross u 0 = 0 := by
    change WithLp.toLp 2 (crossProduct u.ofLp 0) = 0
    rw [map_zero]
    rfl
  have hE : lwElectricField stationary observer 1 1 q t = (q / (4 * Real.pi)) • observer := by
    simpa [stationary, hNorm, hVelocity, hAcceleration, hCrossZero] using h.1
  have hB : lwMagneticField stationary observer 1 1 q t =
      lwCross observer (lwElectricField stationary observer 1 1 q t) := by
    simpa [stationary, hNorm] using h.2
  refine ⟨hE, ?_⟩
  rw [hB, hE]
  change WithLp.toLp 2 (crossProduct observer.ofLp ((q / (4 * Real.pi)) • observer.ofLp)) = 0
  rw [map_smul, cross_self, smul_zero]
  rfl

end CoelestisTest.Electromagnetism
