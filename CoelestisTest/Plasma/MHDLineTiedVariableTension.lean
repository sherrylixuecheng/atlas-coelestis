import Coelestis.Plasma.MHDLineTiedVariableTension

set_option autoImplicit false
namespace Coelestis.Plasma

example (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

example :
    (∫ x in (0 : ℝ)..1, -(0 * (x : ℝ))) = ∫ x in (0 : ℝ)..1, (x : ℝ) * 0 ^ 2 := by simp

end Coelestis.Plasma
