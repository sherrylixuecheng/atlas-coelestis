import Coelestis.MaterialsResponse.BohrVanLeeuwenTranslation

/-! Concrete checks for the bohr–van leeuwen momentum translation model. -/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

open MeasureTheory in
example : deriv (fun b : ℝ => Real.log
    (∫ _ : Unit, (∫ p : ℝ, Real.exp (-(1 : ℝ) * ((p - b) ^ 2 + 0))) ∂Measure.dirac ())) 0 = 0 := by
  exact (shifted_momentum_partition (Measure.dirac ()) (volume : Measure ℝ) (fun p : ℝ => p ^ 2)
    (fun _ => 0) (fun b _ => b) 1 0).2

end Coelestis.MaterialsResponse
