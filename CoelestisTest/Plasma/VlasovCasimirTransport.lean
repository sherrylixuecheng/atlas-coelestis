import Coelestis.Plasma.VlasovCasimirTransport

set_option autoImplicit false
namespace Coelestis.Plasma

example (t : ℝ) (x : ℝ) : HasDerivAt (fun s : ℝ => x + s) 1 t := by
  simpa using (hasDerivAt_id t).const_add x

example : ∫ x : ℝ, (0 : ℝ) = 0 := by simp

end Coelestis.Plasma
