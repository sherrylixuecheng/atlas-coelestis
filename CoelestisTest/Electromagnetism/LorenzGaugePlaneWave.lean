import Coelestis.Electromagnetism.LorenzGaugePlaneWave

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Finset

example : (∑ i : Fin 1, lorenzSign i * (1 : ℝ) ^ 2) ≠ 0 := by
  norm_num [Fin.sum_univ_one, lorenzSign]

example : lorenzPartial (fun x : Fin 1 → ℝ => Real.sin (x 0)) 0 0 = 1 := by
  simp [lorenzPartial, Pi.smul_apply]

end Coelestis.Electromagnetism
