import Coelestis.SolidElectronic.WannierStripOverlap

set_option autoImplicit false

namespace CoelestisTest.SolidElectronic

open Coelestis.SolidElectronic

example : ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧ ∀ z : ℂ, |z.im| ≤ a → δ ≤ (1 : ℂ).re :=
  wannier_overlap_uniform_strip (fun _ => 1) 1 (by norm_num) continuous_const
    (fun _ => rfl) (by intro; norm_num)

example : (1 : ℂ).re = 1 := by norm_num

end CoelestisTest.SolidElectronic
