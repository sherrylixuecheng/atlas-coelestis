import Mathlib

/-!
# QF-20 · Recovering the shell decomposition on the forward cone

Use a positive spectral measure in energy and three-momentum coordinates.
The invariant mass squared is recovered without choosing a mass measure.
For a reduced measure (shell normalization removed), assume a fixed
spatial profile on every invariant-mass window. A reference momentum
window of unit profile then determines the unique mass measure including
any atoms. The profile property is an input, not deduced here from
Lorentz invariance of Wightman distributions.
-/

set_option autoImplicit false
open MeasureTheory Set
namespace Coelestis.QuantumFieldTheory

noncomputable def klMassCoordinates (z : ℝ × (Fin 3 → ℝ)) : ℝ × (Fin 3 → ℝ) :=
  (z.1 ^ 2 - ∑ j, z.2 j ^ 2, z.2)

noncomputable def klEnergyCoordinates (z : ℝ × (Fin 3 → ℝ)) : ℝ × (Fin 3 → ℝ) :=
  (Real.sqrt (z.1 + ∑ j, z.2 j ^ 2), z.2)

/-- The sign of energy is essential to the inverse. -/
theorem kl_positive_inverse (z : ℝ × (Fin 3 → ℝ)) (hz : 0 ≤ z.1) :
    klEnergyCoordinates (klMassCoordinates z) = z := by
  sorry

/-- Identification and uniqueness from rectangular spectral tests. -/
theorem kl_recover_shell_measure
    (μ : Measure (ℝ × (Fin 3 → ℝ))) (ν : Measure (Fin 3 → ℝ)) [SigmaFinite ν]
    (W : Set (Fin 3 → ℝ)) (hn : ν W = 1)
    (hpos : ∀ᵐ z ∂μ, 0 ≤ z.1)
    (hfin : IsFiniteMeasure ((μ.map klMassCoordinates).restrict (univ ×ˢ W)))
    (hprofile : ∀ S T, MeasurableSet S → MeasurableSet T →
      μ.map klMassCoordinates (S ×ˢ T) = μ.map klMassCoordinates (S ×ˢ W) * ν T) :
    ∃! ρ : Measure ℝ, μ.map klMassCoordinates = ρ.prod ν ∧
      μ = (ρ.prod ν).map klEnergyCoordinates := by
  sorry

/-- Forward-cone support excludes negative mass squared. Nonnegative
energy alone, used for the inverse coordinate map, would not suffice. -/
theorem kl_no_spacelike_weight
    (μ : Measure (ℝ × (Fin 3 → ℝ))) (ν : Measure (Fin 3 → ℝ)) [SigmaFinite ν]
    (ρ : Measure ℝ) (W : Set (Fin 3 → ℝ)) (hW : MeasurableSet W) (hn : ν W = 1)
    (hj : μ.map klMassCoordinates = ρ.prod ν)
    (hcone : ∀ᵐ z ∂μ, (∑ j, z.2 j ^ 2) ≤ z.1 ^ 2) :
    ρ (Iio 0) = 0 := by
  sorry

/-! A direct mass-spectrum readout from the recovered positive measure.

This is the scalar spectral step used in the Källén--Lehmann route: once an
explicit positive product factorization is supplied and the momentum factor
is normalized as a probability measure, every integrable function of the
invariant mass is represented by its one-dimensional mass spectrum.  The
factorization is an assumption and is not derived from field axioms here.
-/
theorem kl_two_point_mass_representation
    (μ : Measure (ℝ × (Fin 3 → ℝ))) (ρ : Measure ℝ)
    (ν : Measure (Fin 3 → ℝ)) [SigmaFinite ρ] [SigmaFinite ν]
    [IsProbabilityMeasure ν]
    (hfactor : μ.map klMassCoordinates = ρ.prod ν)
    (g : ℝ → ℂ) (hg : Integrable g ρ) :
    (∫ z, g (klMassCoordinates z).1 ∂μ) = ∫ m, g m ∂ρ := by
  sorry

end Coelestis.QuantumFieldTheory
