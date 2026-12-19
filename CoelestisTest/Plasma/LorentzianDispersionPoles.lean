import Coelestis.Plasma.LorentzianDispersionPoles

open Complex MeasureTheory Set Coelestis.Plasma

example : (∫ t : ℝ in Ioi 0, lorentzianSineKernel 1 1 t) = (1 : ℂ)/2 := by
  simpa using (show (∫ t : ℝ in Ioi 0, Complex.exp (-(0 : ℂ)*t) *
      lorentzianSineKernel 1 1 t) = (1 : ℂ)/2 by
    rw [lorentzian_resolvent_laplace 1 1 0 (by norm_num)]
    norm_num)

example : ((-1 + I : ℂ) + 1)^2 + 1 = 0 := by
  rw [show (-1 + I : ℂ) + 1 = I by ring, Complex.I_sq, neg_add_cancel]
