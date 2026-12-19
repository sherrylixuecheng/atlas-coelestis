import Coelestis.Plasma.LorentzianEquilibriumMemory

/-! A unit-width equilibrium has total mass one and a zero memory at zero lag. -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma Coelestis.Elasticity MeasureTheory

example : (∫ v : ℝ, pnLorentzianSlope 1 v) = 1 := by
  simpa using lorentzian_streaming_transform 1 1 0 zero_lt_one le_rfl

example :
    (-(1 : ℂ) ^ 2 / Complex.I) * (∫ v : ℝ, lorentzianEquilibriumDerivative 1 v) = 0 := by
  simpa using lorentzian_equilibrium_kinetic_memory 1 1 0 1 zero_lt_one one_ne_zero le_rfl

end CoelestisTest.Plasma
