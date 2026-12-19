import Coelestis.Electromagnetism.SilverMuellerPoyntingReciprocity

/-! EL-46 · Unit impedance and a nonzero transverse outgoing pair. -/

set_option autoImplicit false

namespace CoelestisTest.Electromagnetism

open Coelestis.Electromagnetism Matrix

example :
    (((![0, 0, 1] : Fin 3 → ℂ) ⨯₃ ![1, 0, 0]) - (1 : ℂ) • ![0, 1, 0]) = 0 := by
  ext j
  fin_cases j <;> norm_num [cross_apply, vecHead, vecTail]

example : silverMuellerPower 1 (fun _ => 0) ![0, 1, 0] = 1 := by
  norm_num [silverMuellerPower, Fin.sum_univ_three]

end CoelestisTest.Electromagnetism
