import Coelestis.QuantumFieldTheory.KallenLehmannRecovery

open MeasureTheory

open Coelestis.QuantumFieldTheory
open MeasureTheory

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

example (μ : Measure (ℝ × (Fin 3 → ℝ))) (ρ : Measure ℝ)
    (ν : Measure (Fin 3 → ℝ)) [SigmaFinite ρ] [SigmaFinite ν]
    [IsProbabilityMeasure ν]
    (hfactor : μ.map klMassCoordinates = ρ.prod ν)
    (g : ℝ → ℂ) (hg : Integrable g ρ) :
    (∫ z, g (klMassCoordinates z).1 ∂μ) = ∫ m, g m ∂ρ := by
  exact kl_two_point_mass_representation μ ρ ν hfactor g hg
