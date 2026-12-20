import Coelestis.Plasma.PenroseScopeClosed

set_option autoImplicit false
open scoped BigOperators
namespace CoelestisTest.Plasma

open Coelestis.Plasma

example : ∃ η : ℝ, 0 < η ∧ η < 3 ∧
    (∑ i : Fin 1, waterbagDielectricResponse 1 2 1 ((η : ℂ) * Complex.I)) = (1 : ℂ) := by
  simpa using penrose_scope_closed_waterbag_response_root (ι := Fin 1)
    (fun _ => 1) (fun _ => 2) (fun _ => 1) 3 1
    (by norm_num) (by norm_num) (by intro; norm_num)
    (by intro; norm_num) (by intro; norm_num) (by intro; norm_num)
    (by intro; norm_num) (by norm_num [Fin.sum_univ_one])

end CoelestisTest.Plasma
