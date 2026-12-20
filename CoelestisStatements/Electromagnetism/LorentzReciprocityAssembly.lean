import CoelestisStatements.Electromagnetism.ReciprocityRadiatingBox

/-! EL-46 assembly statement under explicit outgoing bounds. -/
set_option autoImplicit false
namespace Coelestis.Electromagnetism
open MeasureTheory
open Filter
open scoped Matrix Topology

theorem lorentz_reciprocity_green_assembly
    {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (n : S → Fin 3 → ℂ) (E₁ E₂ H₁ H₂ : ℝ → S → Fin 3 → ℂ)
    (Z : ℂ) (CE : ℝ) (ε : ℝ → ℝ) (source : ℂ)
    (hZ : Z ≠ 0) (hn : ∀ s j, ‖n s j‖ ≤ 1) (hε : Tendsto ε atTop (𝓝 0))
    (hOutgoing : ∀ᶠ r in atTop, ∀ s j,
      ‖E₁ r s j‖ ≤ CE ∧ ‖E₂ r s j‖ ≤ CE ∧
      ‖(n s ⨯₃ E₁ r s - Z • H₁ r s) j‖ ≤ ε r ∧
      ‖(n s ⨯₃ E₂ r s - Z • H₂ r s) j‖ ≤ ε r)
    (hBoundary : ∀ᶠ r in atTop, source =
      ∫ s, n s ⬝ᵥ (E₁ r s ⨯₃ H₂ r s - E₂ r s ⨯₃ H₁ r s) ∂μ) :
    source = 0 := by sorry

end Coelestis.Electromagnetism
