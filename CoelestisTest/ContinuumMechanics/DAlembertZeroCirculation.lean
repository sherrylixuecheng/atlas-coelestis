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
