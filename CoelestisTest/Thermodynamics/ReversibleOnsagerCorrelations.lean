import Coelestis.Thermodynamics.ReversibleOnsagerCorrelations

set_option autoImplicit false

namespace Coelestis.Thermodynamics

open Matrix Finset

private def swapTransition : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 0 else 1

example :
    ∀ i j : Fin 2, (1 / 2 : ℝ) * swapTransition i j = (1 / 2 : ℝ) * swapTransition j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [swapTransition]

example : (∑ i : Fin 2, ∑ j : Fin 2,
    ((1 / 2 : ℝ) * (swapTransition ^ 1) i j) *
      ((if i = 0 then 1 else 0) * (if j = 1 then 1 else 0))) = 1 / 2 := by
  norm_num [swapTransition, Fin.sum_univ_two]

end Coelestis.Thermodynamics
