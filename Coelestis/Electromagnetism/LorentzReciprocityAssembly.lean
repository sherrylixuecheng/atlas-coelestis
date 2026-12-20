import Coelestis.Electromagnetism.OutgoingGreenDecay
import Mathlib

/-! EL-46 assembly under explicit outgoing-field bounds.

The Green representation is retained as an explicit input to the field-bound
theorem. The assembly therefore records exactly the hypotheses needed by the
radiating reciprocity argument.
-/
set_option autoImplicit false
open Filter
open scoped Topology
namespace Coelestis.Electromagnetism
open MeasureTheory

theorem lorentz_reciprocity_green_assembly
    {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (n : S → Fin 3 → ℂ) (E₁ E₂ H₁ H₂ : ℝ → S → Fin 3 → ℂ)
    (Z : ℂ) (CE : ℝ) (ε : ℝ → ℝ) (source : ℂ)
    (hZ : Z ≠ 0) (hn : ∀ s j, ‖n s j‖ ≤ 1) (hε : Tendsto ε atTop (𝓝 0))
    (hOutgoing : ∀ᶠ r in atTop, ∀ s j,
      ‖E₁ r s j‖ ≤ CE ∧ ‖E₂ r s j‖ ≤ CE ∧
      ‖((crossProduct (n s) (E₁ r s)) - Z • H₁ r s) j‖ ≤ ε r ∧
      ‖((crossProduct (n s) (E₂ r s)) - Z • H₂ r s) j‖ ≤ ε r)
    (hBoundary : ∀ᶠ r in atTop, source =
      ∫ s, dotProduct (n s) ((crossProduct (E₁ r s) (H₂ r s)) - (crossProduct (E₂ r s) (H₁ r s))) ∂μ) :
    source = 0 := by
  exact reciprocity_source_eq_zero_of_outgoing_electric μ n E₁ E₂ H₁ H₂
    Z CE ε source hZ hn hε hOutgoing hBoundary

end Coelestis.Electromagnetism
