import Coelestis.ContinuumMechanics.DAlembertZeroCirculation

/-! # Zero-circulation force tests (FL-02) -/

open Complex Filter Asymptotics Bornology

namespace Coelestis.ContinuumMechanics

example : blasiusForce 1 (fun _ => (1 : ℂ)) 1 = 0 := by
  apply dalembert_blasius_eq_zero (U := 1) (by norm_num) (differentiableOn_const 1)
  simpa using (isBigO_zero (fun z : ℂ => (z ^ 2)⁻¹) (cobounded ℂ))

example : pressureForceOnCircle (fun _ => 2) 1 = 0 := by
  apply dalembert_cylinder_pressure_eq_zero (ρ := 1) (U := 0) (pInf := 2) (by norm_num)
  intro z hz
  simp [cylinderW]

end Coelestis.ContinuumMechanics

namespace DATest
open Coelestis.ContinuumMechanics
open Complex Filter Asymptotics Bornology

-- Uniform stream U = 2 past the unit cylinder, W = 2(1 - 1/z²): zero Blasius force.
example : blasiusForce 1 (cylinderW 2 1 0) 1 = 0 := by
  apply dalembert_blasius_eq_zero (U := 2) (by norm_num)
  · intro z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact absurd hz (by norm_num)
    apply DifferentiableAt.differentiableWithinAt
    unfold cylinderW
    fun_prop (disch := simp [hz0, Real.pi_ne_zero, Complex.I_ne_zero])
  · have hEq : (fun z => cylinderW 2 1 0 z - ((2 : ℝ) : ℂ)) = fun z => (-2 : ℂ) * (z ^ 2)⁻¹ := by
      funext z
      simp [cylinderW, div_eq_mul_inv]
      ring
    rw [hEq]
    exact isBigO_const_mul_self _ _ _

-- U = 3, a = 2, ρ = 1, p∞ = 5: the Bernoulli pressure on the cylinder exerts no force.
example : pressureForceOnCircle
    (fun z => 5 + 1 / 2 * (3 ^ 2 - ‖cylinderW 3 2 0 z‖ ^ 2)) 2 = 0 :=
  dalembert_cylinder_pressure_eq_zero (ρ := 1) (U := 3) (pInf := 5) (by norm_num) _
    (fun _ _ => by norm_num)

end DATest
