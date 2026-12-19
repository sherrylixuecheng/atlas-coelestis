import Coelestis.CondensedMatter.LiebMattisMarshallGroundSpin
import Coelestis.CondensedMatter.LiebMattisPairedReference

/-! # CD-22 · Marshall reference with one excess spin -/

open Coelestis.CondensedMatter

example :
    0 < liebMattisPairedSign (ι := Fin 1) (fun _ => true) *
      liebMattisPairedReference (ι := Fin 1) (κ := Fin 1)
        (fun _ => true) (fun _ => false) (fun _ => true) := by
  rw [lieb_mattis_paired_reference_value]
  simp [liebMattisPairedSign, liebMattisUp]
