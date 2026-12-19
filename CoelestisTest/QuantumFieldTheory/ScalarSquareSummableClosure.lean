import Coelestis.QuantumFieldTheory.ScalarSquareSummableClosure

/-! QF-01 · Zero input is an explicit graph witness for every smearing.
The vacuum-to-one-particle matrix element checks the conjugation convention. -/

open Coelestis.QuantumFieldTheory
open scoped Classical ENNReal

example (a : lp (fun _ : ℕ => ℂ) 2) :
    ((0, 0) : lp (fun _ : ℕ →₀ ℕ => ℂ) 2 × lp (fun _ : ℕ →₀ ℕ => ℂ) 2) ∈
      closure (Set.range fun v => (scalarOccupationEmbed ℕ v, scalarSquareSummableField a v)) := by
  apply subset_closure
  refine ⟨0, ?_⟩
  simp [scalarSquareSummableField, scalarFiniteInputModeField]

example (a : ℂ) (i : ℕ) :
    star (scalarNumberModeField a (Finsupp.single i 1) i 0) = a := by
  rw [← scalar_number_mode_field_coordinate_star a 0 (Finsupp.single i 1) i]
  simp [scalarNumberModeField, BosonicLean.Fock.sqrtC, lp.single_apply_self]
