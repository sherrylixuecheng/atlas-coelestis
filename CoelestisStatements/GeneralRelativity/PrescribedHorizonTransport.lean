import CoelestisStatements.GeneralRelativity.PrescribedHorizonTransport
import CoelestisStatements.GeneralRelativity.NullCutAreaAssembly

/-! Proof assembly for the prescribed-horizon transport child of GR-27.

All cut measures, densities, generator-label spaces, and the transport and
joining laws are hypotheses. This theorem does not derive a horizon from GR
geometry or Raychaudhuri.
-/

set_option autoImplicit false
open MeasureTheory Filter
namespace Coelestis.GeneralRelativity

theorem prescribed_horizon_transport_area
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)
    (first later : X → ℝ) (new : Y → ℝ)
    (hf : Integrable first μ) (hl : Integrable later μ)
    (hn : Integrable new ν)
    (hTransport : first ≤ᵐ[μ] later)
    (hNew : 0 ≤ᵐ[ν] new) :
    (∫ x, first x ∂μ) ≤ (∫ x, later x ∂μ) + (∫ y, new y ∂ν) ∧
      ((∫ x, first x ∂μ) = (∫ x, later x ∂μ) + (∫ y, new y ∂ν) ↔
        later =ᵐ[μ] first ∧ new =ᵐ[ν] 0) := by
  exact null_cut_restricted_area_assembly μ ν first later new hf hl hn hTransport hNew

end Coelestis.GeneralRelativity
