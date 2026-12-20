import Coelestis.Astrophysics.BondiPolytropicConditionalAssembly

set_option autoImplicit false
namespace CoelestisTest.Astrophysics
open Coelestis.Astrophysics

example (Mach : ℝ → ℝ) (h : IsBondiPolytropicProfileAt (4 / 3) 1 (Mach 1)) :
    Mach 1 = 1 := by
  exact h.2.2.2.2 rfl

example (Mach : ℝ → ℝ) (hM : HasDerivAt Mach (-Real.sqrt ((5 - 3 * (4 / 3)) / 2)) 1) :
    HasDerivAt Mach (-Real.sqrt (1 / 2)) 1 := by
  convert hM using 1 <;> norm_num

end CoelestisTest.Astrophysics
