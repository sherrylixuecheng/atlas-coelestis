import Coelestis.NuclearPhysics.BetheBlochHybridAssembly

/-! A spatial matching cutoff whose kinetic value is strictly below the free endpoint. -/

set_option autoImplicit false

namespace CoelestisTest.NuclearPhysics

open Coelestis.NuclearPhysics
open scoped Interval

/-- The same cutoff is 3/2 in spatial recoil and 1 in kinetic transfer.
The spatial endpoint 72/25 corresponds to the kinetic endpoint 8/5. -/
example :
    (∫ Q in (3 / 2 : ℝ)..(72 / 25 : ℝ), betheSpatialHardMomentDensity 2 3 1 5 Q) =
      (∫ T in (1 : ℝ)..(8 / 5 : ℝ), T * betheExactHardTransfer 2 3 1 5 T) := by
  have h := bethe_hybrid_hard_change_of_recoil 2 3 1 5 1
    (by norm_num) (by norm_num) (by norm_num [betheFreeRecoilMax])
  norm_num [betheFreeRecoilMax] at h ⊢ <;> exact h

end CoelestisTest.NuclearPhysics
