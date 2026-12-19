import Coelestis.CondensedMatter.GLPlanarFirstIntegral

set_option autoImplicit false
namespace Coelestis.CondensedMatter

example : (Real.sqrt ((1 : ℝ) ^ 2 - 1 - 2 * Real.log 1)) = 0 := by simp

example (t : ℝ) : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const _ _

end Coelestis.CondensedMatter
