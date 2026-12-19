import Coelestis.Plasma.LorentzianKineticKernel

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma MeasureTheory Filter

example (f df : ℝ → ℂ) (h : ∀ v, HasDerivAt f (df v) v)
    (hf : Integrable f) (hd : Integrable df) (ha : Tendsto f atTop (nhds 0))
    (hb : Tendsto f atBot (nhds 0)) : (∫ v, df v) = 0 := by
  simpa using lorentzian_velocity_derivative_transform f df 0 h (by simpa using hf)
    (by simpa using hd) (by simpa using ha) (by simpa using hb)

end CoelestisTest.Plasma
