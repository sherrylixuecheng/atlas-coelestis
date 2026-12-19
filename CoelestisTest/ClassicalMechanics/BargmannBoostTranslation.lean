import Coelestis.ClassicalMechanics.BargmannBoostTranslation

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

example : bargmannBoostTranslation 2 (1, 0, 0) (0, 3, 0) = (1, 3, 6) := by
  norm_num [bargmannBoostTranslation]

example : bargmannBoostTranslation 2 (0, 3, 0) (1, 0, 0) = (1, 3, 0) := by
  norm_num [bargmannBoostTranslation]

end Coelestis.ClassicalMechanics
