import Coelestis.CriticalPhenomena.IsingFKGCorrelation

/-!
# Tests for the Ising FKG inequality (extends CP-14)

* Non-vacuity: the hypotheses of `ising_fkg` and `ising_fkg_nonneg` hold together for the
  one-dimensional lattice `ℤ` (GibbsMeasure's `latticeGraph 1`) with `J = 1`, `h = -1`, `β = 1`,
  the volume `{0}` and the all-plus boundary condition.
* Known answer: at infinite temperature `β = 0` the finite-volume Ising weights are uniform,
  `2^{-|Λ|}` for every inner configuration.
-/

set_option autoImplicit false

open MeasureTheory.GibbsMeasure

namespace Coelestis.CriticalPhenomena.IsingFKGCorrelationTest

/-- Non-vacuity witness for `ising_fkg`: a concrete ferromagnetic system with negative field
and two increasing (constant) observables. -/
example :
    (∑ ζ, isingDensity (latticeGraph 1) 1 (-1) 1 {0} (fun _ ↦ true) ζ * (fun _ ↦ (2 : ℝ)) ζ) *
        (∑ ζ, isingDensity (latticeGraph 1) 1 (-1) 1 {0} (fun _ ↦ true) ζ *
          (fun _ ↦ (-3 : ℝ)) ζ)
      ≤ ∑ ζ, isingDensity (latticeGraph 1) 1 (-1) 1 {0} (fun _ ↦ true) ζ *
          ((fun _ ↦ (2 : ℝ)) ζ * (fun _ ↦ (-3 : ℝ)) ζ) :=
  ising_fkg (latticeGraph 1) 1 (-1) 1 zero_le_one zero_le_one {0} (fun _ ↦ true)
    (F := fun _ ↦ (2 : ℝ)) (G' := fun _ ↦ (-3 : ℝ)) monotone_const monotone_const

/-- Non-vacuity witness for `ising_fkg_nonneg`. -/
example :
    (∑ ζ, isingDensity (latticeGraph 1) 1 0 1 {0} (fun _ ↦ true) ζ * (fun _ ↦ (1 : ℝ)) ζ) *
        (∑ ζ, isingDensity (latticeGraph 1) 1 0 1 {0} (fun _ ↦ true) ζ * (fun _ ↦ (1 : ℝ)) ζ)
      ≤ ∑ ζ, isingDensity (latticeGraph 1) 1 0 1 {0} (fun _ ↦ true) ζ *
          ((fun _ ↦ (1 : ℝ)) ζ * (fun _ ↦ (1 : ℝ)) ζ) :=
  ising_fkg_nonneg (latticeGraph 1) 1 0 1 zero_le_one zero_le_one {0} (fun _ ↦ true)
    (F := fun _ ↦ (1 : ℝ)) (G' := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
    monotone_const monotone_const

/-- Known answer: at `β = 0` every inner configuration of a volume `Λ` has weight `2^{-|Λ|}`. -/
example (Λ : Finset (Fin 1 → ℤ)) (ω : (Fin 1 → ℤ) → Bool) (ζ : Λ → Bool) :
    isingDensity (latticeGraph 1) 1 0 0 Λ ω ζ = ((2 : ℝ) ^ Λ.card)⁻¹ := by
  simp [isingDensity, isingWeight, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

end Coelestis.CriticalPhenomena.IsingFKGCorrelationTest
