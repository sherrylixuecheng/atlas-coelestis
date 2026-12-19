import Coelestis.SoftMatter.OnsagerQuadrupoleTrial

set_option autoImplicit false

namespace CoelestisTest.SoftMatter

open Coelestis.SoftMatter

example : onsagerQuadrupoleTrial 0 = 1 / 2 := by
  norm_num [onsagerQuadrupoleTrial, onsagerTrialQuadrupole]

example : (∫ x in (-1 : ℝ)..1, onsagerQuadrupoleTrial x * onsagerTrialQuadrupole x / 2) = 1 / 5 :=
  (onsager_quadrupole_trial_beats_isotropy 1 (by norm_num)).2.2.1

end CoelestisTest.SoftMatter
