import Coelestis.SolidElectronic.EffectiveMassSchwartzFourier

set_option autoImplicit false

open FourierTransform Set
open scoped SchwartzMap

namespace Coelestis.SolidElectronic

/-- With zero potential and curvature, only the constant band edge remains. -/
example (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    effectiveMassSchwartzAction 3 0 0 f x = 3 * f x := by
  simp [effectiveMassSchwartzAction]

/-- The zero envelope obeys the support assumption for the unit window. -/
example (V : 𝓢(ℝ, ℂ)) (p : ℝ) :
    (𝓕 (effectiveMassSchwartzAction 3 2 V 0)) p = 0 := by
  rw [fourier_effectiveMassSchwartzAction 3 2 (-1) 1 V 0 (by simp)]
  simp [continuumEnvelopeAction]

end Coelestis.SolidElectronic
