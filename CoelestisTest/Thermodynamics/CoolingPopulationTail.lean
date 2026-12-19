import Coelestis.Thermodynamics.CoolingPopulationTail

set_option autoImplicit false

open Coelestis.Thermodynamics

open Finset

-- The unit-capacity bound is sharp for a capture map supported on the heavier slot.
example : ∑ i ∈ ({0} : Finset (Fin 2))ᶜ, (![3 / 4, 1 / 4] : Fin 2 → ℝ) i ≤
    ∑ i : Fin 2, (![3 / 4, 1 / 4] : Fin 2 → ℝ) i * (1 - (![1, 0] : Fin 2 → ℝ) i) := by
  apply cooling_population_tail _ _ _ (1 / 2)
  · norm_num
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · intro i hi
    fin_cases i <;> norm_num at hi <;> norm_num
  · intro i hi
    fin_cases i <;> norm_num at hi <;> norm_num
