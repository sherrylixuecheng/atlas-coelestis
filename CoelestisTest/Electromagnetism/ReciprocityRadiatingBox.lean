import Coelestis.Electromagnetism.ReciprocityRadiatingBox

/-! Two transverse plane waves with a common admittance have zero vector
reciprocity flux even when they use different polarizations. -/

set_option autoImplicit false

namespace CoelestisTest.Electromagnetism

open Coelestis.Electromagnetism Matrix
open scoped Matrix

example (i : Fin 3) :
    (![(1 : ℂ), 0, 0] ⨯₃ ![-(1 : ℂ), 0, 0] -
      ![(0 : ℂ), 1, 0] ⨯₃ ![(0 : ℂ), 1, 0]) i = 0 := by
  have h := reciprocity_outgoing_vector_bound ![(0 : ℂ), 0, 1]
    ![1, 0, 0] ![0, 1, 0] ![0, 1, 0] ![-1, 0, 0] 1 one_ne_zero 1 0
    zero_le_one le_rfl
    (fun j => by fin_cases j <;> norm_num)
    (fun j => by fin_cases j <;> norm_num)
    (by norm_num [dotProduct, Fin.sum_univ_three])
    (by norm_num [dotProduct, Fin.sum_univ_three])
    (fun j => by fin_cases j <;> norm_num [cross_apply, Pi.sub_apply, Pi.smul_apply])
    (fun j => by fin_cases j <;> norm_num [cross_apply, Pi.sub_apply, Pi.smul_apply]) i
  exact norm_eq_zero.mp (le_antisymm (by simpa using h) (norm_nonneg _))

end CoelestisTest.Electromagnetism
