import Coelestis.Environmental.BandAbsorptionDoublingDeficit

/-!
Tests for `Coelestis.Environmental.BandAbsorptionDoublingDeficit` (catalogue id EG-08).
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Environmental.Test

open Coelestis.Environmental

/-- Non-vacuity at unit parameters. -/
example : bandAbsorption 1 1 0 (2 * 1) - bandAbsorption 1 1 0 1 < 2 * 1 * Real.log 2 :=
  (bandAbsorption_doubling_shortfall 1 1 0 1 one_pos one_pos one_pos).1

/-- Constant doubling increments are impossible at any amount. -/
example (C : ℝ) (hC : 0 < C) :
    bandAbsorption 1 1 0 (2 * C) - bandAbsorption 1 1 0 C ≠ 2 * 1 * Real.log 2 :=
  (bandAbsorption_doubling_shortfall 1 1 0 C one_pos one_pos hC).1.ne

end Coelestis.Environmental.Test
