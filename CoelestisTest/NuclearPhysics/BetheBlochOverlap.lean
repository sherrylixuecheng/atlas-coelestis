import Coelestis.NuclearPhysics.BetheBlochOverlap

/-! A nondegenerate overlap band below a finite relativistic hard endpoint. -/

set_option autoImplicit false

namespace CoelestisTest.NuclearPhysics

open Coelestis.NuclearPhysics
open scoped Interval

/-- At spatial recoil 3/2, the kinetic transfer is one and the Jacobian is one half. -/
example : betheSpatialHardMomentDensity 2 3 1 5 (3 / 2) = 31 / 100 := by
  have hSqrt : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [betheSpatialHardMomentDensity, betheExactHardTransfer, betheFreeRecoilMax, hSqrt]

/-- The hard branch has positive below-endpoint width on the test band [1,2]. -/
example :
    let diff := Real.log 2 - ∫ Q in (1 : ℝ)..2, betheSpatialHardMomentDensity 2 3 1 5 Q
    0 ≤ diff ∧ diff ≤ 22 / 25 := by
  have h := bethe_spatial_hard_integral_rutherford_bound 2 3 1 5 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [betheFreeRecoilMax])
  norm_num at h ⊢ <;> exact h

end CoelestisTest.NuclearPhysics
