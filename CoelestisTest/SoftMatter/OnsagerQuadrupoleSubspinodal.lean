import Coelestis.SoftMatter.OnsagerQuadrupoleSubspinodal

/-! # PS-13 · Isotropic entropy and nonzero ordered trial -/

set_option autoImplicit false

namespace CoelestisTest.SoftMatter

open Coelestis.SoftMatter

example : onsagerQuadrupoleEntropy 0 = 0 := by
  simp [onsagerQuadrupoleEntropy]

example : 1 + (1 / 10 : ℝ) * onsagerTrialQuadrupole 1 = 11 / 10 := by
  norm_num [onsagerTrialQuadrupole]

example : onsagerQuadrupoleEntropy (1 / 10) < (199 / 2000) * (1 / 10) ^ 2 :=
  sub_neg.mp onsager_quadrupole_subspinodal.2

end CoelestisTest.SoftMatter
