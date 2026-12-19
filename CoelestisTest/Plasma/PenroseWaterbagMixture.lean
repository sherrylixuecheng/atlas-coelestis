import Coelestis.Plasma.PenroseWaterbagMixture

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma

example : waterbagSusceptibility 1 2 1 0 = 1 := by
  norm_num [waterbagSusceptibility]

example : ∃ η : ℝ, 0 < η ∧ η < 3 ∧
    waterbagDielectricResponse 1 2 1 ((η : ℂ) * Complex.I) +
      waterbagDielectricResponse 1 3 1 ((η : ℂ) * Complex.I) = 1 := by
  have h := penrose_waterbag_mixture_growing_mode (ι := Fin 2)
    (fun _ => 1) (fun i => if i = 0 then 2 else 3) (fun _ => 1) 3 1
    (by norm_num) (by norm_num) (by intro; norm_num)
    (by intro i; split <;> norm_num) (by intro; norm_num) (by intro i; split <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
  simpa [Fin.sum_univ_two] using h

end CoelestisTest.Plasma
