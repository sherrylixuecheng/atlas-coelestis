import Coelestis.SolidElectronic.EffectiveMassSlowPotential

/-!
# Tests for the BS-09 weak slowly varying scalar potential
-/

set_option autoImplicit false

open FourierTransform MeasureTheory

namespace Coelestis.SolidElectronic

example : ∃ (δ : ℝ) (V : ℝ → ℂ), 0 < δ ∧ Integrable V :=
  ⟨2, 0, by norm_num, integrable_zero _ _ _⟩

example (V : ℝ → ℂ) : effectiveMassSlowPotential 2 V 3 = (4 : ℝ) • V 6 := by
  norm_num [effectiveMassSlowPotential]

end Coelestis.SolidElectronic
