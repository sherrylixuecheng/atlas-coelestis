import Coelestis.CondensedMatter.FermiGasFixedNumber
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Coelestis.CondensedMatter

example : fermiOccupation 1 1 2 = 1 / 2 := by norm_num [fermiOccupation]

example : fermiThermalMoment (fun _ : Unit => 1) 1 2 2 = 0 := by
  norm_num [fermiThermalMoment]

-- Symmetric levels keep the mean number equal to one at every temperature.
private theorem pair_occupation (t : ℝ) :
    fermiOccupation 1 0 t + fermiOccupation (-1) 0 t = 1 := by
  simp only [fermiOccupation, sub_zero]
  rw [show (-1 : ℝ) / t = -(1 / t) by ring, Real.exp_neg]
  field_simp
  ring

private theorem pair_number (t : ℝ) :
    (∑ i : Fin 2, fermiOccupation ((![1, -1] : Fin 2 → ℝ) i) 0 t) = 1 := by
  simpa [Fin.sum_univ_two] using pair_occupation t

private theorem pair_number_stationary :
    HasDerivAt (fun t => ∑ i : Fin 2, fermiOccupation ((![1, -1] : Fin 2 → ℝ) i) 0 t)
      0 1 := by
  have heq : (fun t => ∑ i : Fin 2, fermiOccupation ((![1, -1] : Fin 2 → ℝ) i) 0 t)
      = fun _ => 1 := funext pair_number
  rw [heq]
  exact hasDerivAt_const _ _

private theorem pair_moment :
    fermiThermalMoment (![1, -1] : Fin 2 → ℝ) 0 1 0 ≠ 0 := by
  simp [fermiThermalMoment, fermiThermalWeight, Fin.sum_univ_two]
  positivity

-- The symmetric pair has heat capacity 2 e / (1 + e)^2 at T = 1.
example : HasDerivAt (fun t => ∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i *
    fermiOccupation ((![1, -1] : Fin 2 → ℝ) i) 0 t)
    (2 * Real.exp 1 / (1 + Real.exp 1)^2) 1 := by
  have h := fermi_fixed_number_heat_capacity (![1, -1] : Fin 2 → ℝ) (μ := fun _ => 0)
    (T := 1) (μdot := 0) (by norm_num) (hasDerivAt_const _ _) pair_moment pair_number_stationary
  convert h using 1
  simp [fermiThermalMoment, fermiThermalWeight, Fin.sum_univ_two, Real.exp_neg]
  field_simp
  ring
