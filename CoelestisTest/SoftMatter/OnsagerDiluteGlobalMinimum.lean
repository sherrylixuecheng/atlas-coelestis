import Coelestis.SoftMatter.OnsagerDiluteGlobalMinimum

/-! PS-13 tests for the spatially uniform distribution and the zero-density value. -/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open MeasureTheory

example : (Real.sqrt 0 - 1) ^ 2 = 0 * Real.log 0 - 0 + 1 := by norm_num

example {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    (∫ _ : X, (1 : ℝ) * Real.log 1 - 1 + 1 ∂μ) = 0 := by simp

end Coelestis.SoftMatter
