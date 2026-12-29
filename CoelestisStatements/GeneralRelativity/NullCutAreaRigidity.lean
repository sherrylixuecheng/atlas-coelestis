import CoelestisStatements.GeneralRelativity.NullCutAreaEquality
open MeasureTheory
set_option autoImplicit false
namespace Coelestis.GeneralRelativity
/-- Equal transported cut areas force equality of old densities and no new-generator area. -/
theorem null_cut_area_rigidity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (first later : X → ℝ) (new : Y → ℝ)
    (hf : Integrable first μ) (hl : Integrable later μ) (hn : Integrable new ν)
    (hOld : first ≤ᵐ[μ] later) (hNew : 0 ≤ᵐ[ν] new)
    (hArea : (∫ x, first x ∂μ) = (∫ x, later x ∂μ) + (∫ y, new y ∂ν)) :
    later =ᵐ[μ] first ∧ new =ᵐ[ν] 0 := by sorry
end Coelestis.GeneralRelativity
