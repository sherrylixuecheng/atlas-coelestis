import Coelestis.Plasma.LorentzianKineticVolterra

/-! Non-vacuity and a zero-signal check for PL-08. -/

set_option autoImplicit false

open MeasureTheory

namespace CoelestisTest.Plasma

open Coelestis.Plasma

example (k t : ℝ) : lorentzianFreeDensity (fun _ => 0) k t = 0 := by
  simp [lorentzianFreeDensity]

example :
    (∫ _ : ℝ, (0 : ℂ)) = lorentzianFreeDensity (fun _ => 0) 1 1 +
      ∫ s in (0 : ℝ)..1, ((-(1 : ℂ) ^ 2) * ((1 - s : ℝ) : ℂ) *
        (Real.exp (-(1 * |(1 : ℝ)|) * (1 - s)) : ℂ)) * (∫ _ : ℝ, (0 : ℂ)) := by
  apply lorentzian_kinetic_volterra (fun _ _ => 0) 1 1 1 1
  · norm_num
  · norm_num
  · norm_num
  · simpa only [integral_zero] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  · intro v s _
    simpa using (hasDerivAt_const s (0 : ℂ))
  · simp
  · simp

end CoelestisTest.Plasma
