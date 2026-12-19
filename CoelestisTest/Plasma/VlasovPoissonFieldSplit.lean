import Coelestis.Plasma.VlasovPoissonFieldSplit

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma MeasureTheory

example : ‖∫ _ : Unit, (1 : ℝ) ∂Measure.dirac ()‖ = 1 := by simp

example : ‖∫ _ : Unit, (1 : ℝ) ∂Measure.dirac ()‖ ≤
    0 + (∫ _ : Unit, (1 : ℝ) ∂Measure.dirac ()) := by
  have h := vlasovPoisson_field_near_far (Measure.dirac ()) ∅ MeasurableSet.empty
    (fun _ => (1 : ℝ)) (fun _ => 1) 0 1 1 (by norm_num) (by norm_num)
    (by intro; norm_num) (by simp) (by intro; simp)
    (by simp) (by simp) (by simp) (by simp)
  simpa using h

end CoelestisTest.Plasma
