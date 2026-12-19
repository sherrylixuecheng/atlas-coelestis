import Coelestis.QuantumFieldTheory.KallenLehmannRecovery

open Coelestis.QuantumFieldTheory

example : klMassCoordinates (3, 0) = (9, 0) := by
  norm_num [klMassCoordinates]

example : klEnergyCoordinates (klMassCoordinates (-3, 0)) ≠ (-3, 0) := by
  intro h
  have he := congrArg Prod.fst h
  have hp : 0 ≤ (klEnergyCoordinates (klMassCoordinates (-3, 0))).1 := Real.sqrt_nonneg _
  rw [he] at hp
  norm_num at hp

example (p : Fin 3 → ℝ) : klEnergyCoordinates (klMassCoordinates (1,p)) = (1,p) :=
  kl_positive_inverse _ zero_le_one
