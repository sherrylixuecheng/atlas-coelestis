import Coelestis.CondensedMatter.LiebMattisPairedReference

/-! # CD-22 · One singlet pair and one excess spin -/

open Coelestis.CondensedMatter

example : liebMattisPairedReference (ι := Fin 1) (κ := Fin 1)
    (fun _ => true) (fun _ => false) (fun _ => true) = 1 :=
  lieb_mattis_paired_reference_value

example : liebMattisPairedReference (ι := Fin 1) (κ := Fin 1)
    (fun _ => false) (fun _ => true) (fun _ => true) = -1 := by
  simp [liebMattisPairedReference, liebMattisUp, Fin.prod_univ_one]

open Coelestis.CondensedMatter Matrix
open scoped Matrix

-- Lieb–Mattis paired reference: two singlets (↑↓)(↓↑) and one excess up spin.
example : liebMattisPairedReference (ι := Fin 2) (κ := Fin 1)
    ![true, false] ![false, true] (fun _ => true) = -1 := by
  simp [liebMattisPairedReference, liebMattisUp, Fin.prod_univ_two]

example : 0 < liebMattisPairedSign (ι := Fin 2) ![true, false] *
    liebMattisPairedReference (ι := Fin 2) (κ := Fin 1)
      ![true, false] ![false, true] (fun _ => true) := by
  simp [liebMattisPairedSign, liebMattisPairedReference, liebMattisUp, Fin.prod_univ_two]

-- Magnetization: two pairs and three excess spins give S_z = 3/2.
example : (∑ i, (liebMattisUp (![true, false] i) + liebMattisUp (![false, true] i))) +
      (∑ j : Fin 3, liebMattisUp ((fun _ => true) j)) -
      ((2 * (Fintype.card (Fin 2) : ℝ) + Fintype.card (Fin 3)) / 2) = 3 / 2 := by
  rw [lieb_mattis_paired_magnetization (ι := Fin 2) (κ := Fin 3) ![true, false] ![false, true]
    (fun _ => true) (by simp [liebMattisPairedReference, liebMattisUp, Fin.prod_univ_two])]
  norm_num
