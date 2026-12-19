import Coelestis.CriticalPhenomena.BerlinKacFullLogError

/-!
CP-19 · A genuine saddle with a single zero mode and positive inverse temperature.
-/

set_option autoImplicit false

open Coelestis.CriticalPhenomena
open scoped BigOperators

example : let error := ∑ i ∈ (Finset.univ : Finset Unit).erase (),
      (Real.log (1 + (0 : ℝ)) - Real.log 0)
    0 ≤ error ∧ error ≤ (1 - 1) / (1 : ℝ) := by
  simpa using berlinKac_excited_log_error (fun _ : Unit => 0) () 1 1 1
    (by norm_num) (by norm_num) rfl (by simp)
    (by norm_num [berlinKacResolvent]) (by simp)

namespace Coelestis.CriticalPhenomena

example : |Real.log (1 / 2 : ℝ)| ≤ Real.log 2 + 1 := by
  have h := berlinKac_full_log_error (ι := Unit) (fun _ => 0) ()
    2 (1 / 2) 1 (by norm_num) (by norm_num) rfl
    (fun i hi => (hi (Subsingleton.elim _ _)).elim)
    (by norm_num [berlinKacResolvent])
    (by norm_num [Finset.univ_unique])
    (by norm_num)
  norm_num [Finset.univ_unique] at h ⊢
  exact h

end Coelestis.CriticalPhenomena
