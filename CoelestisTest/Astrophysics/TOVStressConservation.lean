import Coelestis.Astrophysics.TOVStressConservation

open Coelestis.Astrophysics Matrix

-- The vacuum stress vanishes throughout a flat static coordinate chart.
example (x : Fin 4 → ℝ) :
    HasDerivAt (fun _ : ℝ => (0 : ℝ)) (-(0 + 0) * 0) (x 1) := by
  apply tov_pressure_of_covariant_conservation (fun _ => ![-1, 1, 1, 1])
    (fun _ => 0) (fun _ => 0) (fun _ => 0) x
  · intro i
    fin_cases i <;> norm_num
  · intro y
    simp
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · simp [tovMixedDiv, tovMixedStress, Lightlike.pd, Matrix.diagonal_apply]

-- The constitutive entries of the mixed stress carry the expected signs.
example : tovMixedStress (fun _ => 3) (fun _ => 2) (fun _ => 0) 0 0 = -3 ∧
    tovMixedStress (fun _ => 3) (fun _ => 2) (fun _ => 0) 1 1 = 2 := by
  norm_num [tovMixedStress]
