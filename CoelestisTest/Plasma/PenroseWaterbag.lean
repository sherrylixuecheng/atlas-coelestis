import Coelestis.Plasma.PenroseWaterbag

set_option autoImplicit false

namespace Coelestis.Plasma

example : ∃ η : ℝ, 0 < η ∧ η < 2 ∧ waterbagDielectricResponse 1 2 2 ((η : ℂ) * Complex.I) = 1 := by
  simpa using penrose_doubleWaterbag_growing_mode 1 2 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : waterbagSusceptibility 1 2 2 1 = 2 / 5 := by
  norm_num [waterbagSusceptibility]

end Coelestis.Plasma
