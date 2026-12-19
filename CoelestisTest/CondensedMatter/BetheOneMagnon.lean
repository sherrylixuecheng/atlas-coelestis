import Coelestis.CondensedMatter.BetheOneMagnon

/-! The alternating plane wave on a four-site ring has shifted energy −2 for J = 1. -/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

example : xxxOneMagnon 1 (fun x : ℤ => (-1 : ℂ) ^ x) 0 = -2 := by
  have h := (xxxOneMagnon_periodic_eigenpair 4 (by decide) 1 (-1) (by norm_num)).2.2 0
  norm_num at h
  exact h

end Coelestis.CondensedMatter
