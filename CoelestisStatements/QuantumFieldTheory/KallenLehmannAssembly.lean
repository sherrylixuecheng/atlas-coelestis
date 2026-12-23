import CoelestisStatements.QuantumFieldTheory.KallenLehmannShellMeasure
import CoelestisStatements.QuantumFieldTheory.KallenLehmannRecovery

/-!
# QF-20 · Recovered shell measure and shell pairing

This restricted assembly combines conditional shell-measure recovery with the
positive-energy shell pairing formula. It does not assert the general
continuum Källén–Lehmann representation.
Human route: the spectral-measure decomposition and shell pairing follow the
Källén--Lehmann construction; see Reed--Simon, vol. II, p. 80,
https://www.astrosen.unam.mx/~aceves/Metodos/ebooks/reed_simon2.pdf#page=80.
-/

set_option autoImplicit false
open MeasureTheory Set
namespace Coelestis.QuantumFieldTheory

theorem kl_recovered_shell_pairing
    (μ : Measure (ℝ × (Fin 3 → ℝ))) (ν : Measure (Fin 3 → ℝ)) [SigmaFinite ν]
    (W : Set (Fin 3 → ℝ)) (hn : ν W = 1)
    (hpos : ∀ᵐ z ∂μ, 0 ≤ z.1)
    (hfin : IsFiniteMeasure ((μ.map klMassCoordinates).restrict (univ ×ˢ W)))
    (hprofile : ∀ S T, MeasurableSet S → MeasurableSet T →
      μ.map klMassCoordinates (S ×ˢ T) = μ.map klMassCoordinates (S ×ˢ W) * ν T)
    (hσ : ∀ ρ : Measure ℝ, μ.map klMassCoordinates = ρ.prod ν → SigmaFinite ρ) :
    ∃! ρ : Measure ℝ,
      μ.map klMassCoordinates = ρ.prod ν ∧
      μ = (ρ.prod ν).map klEnergyCoordinates ∧
      ∀ (f : (ℝ × (Fin 3 → ℝ)) → ℂ),
        AEStronglyMeasurable f μ →
        Integrable f μ →
        (∫ z, f z ∂μ) = ∫ m, ∫ p,
          f (Real.sqrt (m + ∑ j, (p j)^2), p) ∂ν ∂ρ := by
  sorry

/-! The recovered mass measure has no negative mass-square weight when the
original spectral measure is supported in the forward cone. -/
theorem kl_recovered_no_spacelike_weight
    (μ : Measure (ℝ × (Fin 3 → ℝ))) (ν : Measure (Fin 3 → ℝ)) [SigmaFinite ν]
    (ρ : Measure ℝ) (W : Set (Fin 3 → ℝ)) (hW : MeasurableSet W) (hn : ν W = 1)
    (hj : μ.map klMassCoordinates = ρ.prod ν)
    (hcone : ∀ᵐ z ∂μ, (∑ j, z.2 j ^ 2) ≤ z.1 ^ 2) :
    ρ (Iio 0) = 0 := by
  sorry

theorem kl_no_negative_mass_closure (ρ : Measure ℝ) (hNo : ρ (Iio 0) = 0) :
    ρ (Iic 0) = ρ ({0} : Set ℝ) := by
  sorry

theorem kl_no_negative_mass_massless_atom_iff
    (ρ : Measure ℝ) (hNo : ρ (Iio 0) = 0) :
    (ρ (Iic 0) = 0 ↔ ρ ({0} : Set ℝ) = 0) := by
  sorry

theorem kl_no_negative_mass_strictly_positive_support_iff
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hNo : ρ (Iio 0) = 0) :
    (ρ (Iic 0) = 0 ↔ ρ (Ioi 0) = ρ univ) := by
  sorry

theorem kl_no_negative_mass_positive_plus_atom_split
    (ρ : Measure ℝ) (hNo : ρ (Iio 0) = 0) :
    ρ (Ioi 0) + ρ ({0} : Set ℝ) = ρ univ := by
  sorry

theorem kl_recovered_shell_parent_assembly
    (μ : Measure (ℝ × (Fin 3 → ℝ))) (ν : Measure (Fin 3 → ℝ)) [SigmaFinite ν]
    (W : Set (Fin 3 → ℝ)) (hW : MeasurableSet W) (hn : ν W = 1)
    (hpos : ∀ᵐ z ∂μ, 0 ≤ z.1)
    (hfin : IsFiniteMeasure ((μ.map klMassCoordinates).restrict (univ ×ˢ W)))
    (hprofile : ∀ S T, MeasurableSet S → MeasurableSet T →
      μ.map klMassCoordinates (S ×ˢ T) = μ.map klMassCoordinates (S ×ˢ W) * ν T)
    (hσ : ∀ ρ : Measure ℝ, μ.map klMassCoordinates = ρ.prod ν → SigmaFinite ρ)
    (hcone : ∀ᵐ z ∂μ, (∑ j, z.2 j ^ 2) ≤ z.1 ^ 2) :
    ∃! ρ : Measure ℝ,
      μ.map klMassCoordinates = ρ.prod ν ∧
      μ = (ρ.prod ν).map klEnergyCoordinates ∧
      (∀ f : (ℝ × (Fin 3 → ℝ)) → ℂ,
        AEStronglyMeasurable f μ → Integrable f μ →
        (∫ z, f z ∂μ) = ∫ m, ∫ p,
          f (Real.sqrt (m + ∑ j, (p j)^2), p) ∂ν ∂ρ) ∧
      ρ (Iio 0) = 0 := by
  sorry

/-! The recovered spectral measure has no negative mass-square weight, so its
nonpositive half-line is exactly the possible massless atom. -/
theorem kl_recovered_shell_massless_atom_closure
    (μ : Measure (ℝ × (Fin 3 → ℝ))) (ν : Measure (Fin 3 → ℝ)) [SigmaFinite ν]
    (W : Set (Fin 3 → ℝ)) (hW : MeasurableSet W) (hn : ν W = 1)
    (hpos : ∀ᵐ z ∂μ, 0 ≤ z.1)
    (hfin : IsFiniteMeasure ((μ.map klMassCoordinates).restrict (univ ×ˢ W)))
    (hprofile : ∀ S T, MeasurableSet S → MeasurableSet T →
      μ.map klMassCoordinates (S ×ˢ T) = μ.map klMassCoordinates (S ×ˢ W) * ν T)
    (hσ : ∀ ρ : Measure ℝ, μ.map klMassCoordinates = ρ.prod ν → SigmaFinite ρ)
    (hcone : ∀ᵐ z ∂μ, (∑ j, z.2 j ^ 2) ≤ z.1 ^ 2) :
    ∃! ρ : Measure ℝ,
      μ.map klMassCoordinates = ρ.prod ν ∧
      μ = (ρ.prod ν).map klEnergyCoordinates ∧
      (∀ f : (ℝ × (Fin 3 → ℝ)) → ℂ,
        AEStronglyMeasurable f μ → Integrable f μ →
        (∫ z, f z ∂μ) = ∫ m, ∫ p,
          f (Real.sqrt (m + ∑ j, (p j)^2), p) ∂ν ∂ρ) ∧
      ρ (Iio 0) = 0 ∧ ρ (Iic 0) = ρ ({0} : Set ℝ) := by
  sorry

/-! The nonpositive atom and the strictly positive continuum exhaust the
recovered mass measure. This is the measure-theoretic parent split of the
massless/massive spectral sectors. -/
theorem kl_recovered_massless_positive_split
    (μ : Measure (ℝ × (Fin 3 → ℝ))) (ν : Measure (Fin 3 → ℝ)) [SigmaFinite ν]
    (W : Set (Fin 3 → ℝ)) (hW : MeasurableSet W) (hn : ν W = 1)
    (hpos : ∀ᵐ z ∂μ, 0 ≤ z.1)
    (hfin : IsFiniteMeasure ((μ.map klMassCoordinates).restrict (univ ×ˢ W)))
    (hprofile : ∀ S T, MeasurableSet S → MeasurableSet T →
      μ.map klMassCoordinates (S ×ˢ T) = μ.map klMassCoordinates (S ×ˢ W) * ν T)
    (hσ : ∀ ρ : Measure ℝ, μ.map klMassCoordinates = ρ.prod ν → SigmaFinite ρ)
    (hcone : ∀ᵐ z ∂μ, (∑ j, z.2 j ^ 2) ≤ z.1 ^ 2) :
    ∃! ρ : Measure ℝ,
      μ.map klMassCoordinates = ρ.prod ν ∧
      μ = (ρ.prod ν).map klEnergyCoordinates ∧
      (∀ f : (ℝ × (Fin 3 → ℝ)) → ℂ,
        AEStronglyMeasurable f μ → Integrable f μ →
        (∫ z, f z ∂μ) = ∫ m, ∫ p,
          f (Real.sqrt (m + ∑ j, (p j)^2), p) ∂ν ∂ρ) ∧
      ρ (Iio 0) = 0 ∧
      ρ (Iic 0) = ρ ({0} : Set ℝ) ∧
      ρ (Ioi 0) + ρ (Iic 0) = ρ univ := by
  sorry

end Coelestis.QuantumFieldTheory
