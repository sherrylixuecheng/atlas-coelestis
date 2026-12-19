import Coelestis.CondensedMatter.LiebMattisPairedReference

/-! # CD-22 · One singlet pair and one excess spin -/

open Coelestis.CondensedMatter

example : liebMattisPairedReference (ι := Fin 1) (κ := Fin 1)
    (fun _ => true) (fun _ => false) (fun _ => true) = 1 :=
  lieb_mattis_paired_reference_value

example : liebMattisPairedReference (ι := Fin 1) (κ := Fin 1)
    (fun _ => false) (fun _ => true) (fun _ => true) = -1 := by
  simp [liebMattisPairedReference, liebMattisUp, Fin.prod_univ_one]
