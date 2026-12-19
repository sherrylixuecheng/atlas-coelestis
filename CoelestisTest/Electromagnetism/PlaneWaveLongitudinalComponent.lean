import Coelestis.Electromagnetism.PlaneWaveLongitudinalComponent

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Finset

example : ∀ z z' : ℝ, (∑ i : Fin 1, (1 : ℝ) * ((fun _ : ℝ => (2 : ℝ)) z)) =
    ∑ i : Fin 1, (1 : ℝ) * ((fun _ : ℝ => (2 : ℝ)) z') := by
  exact plane_wave_longitudinal_constant (fun _ : Fin 1 => 1) (fun _ _ => 2)
    (by intro i; fun_prop) (by simp)

example : (∑ _ : Fin 1, (1 : ℝ) * 2) = 2 := by norm_num

end Coelestis.Electromagnetism
