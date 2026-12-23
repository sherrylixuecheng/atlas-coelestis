import Coelestis.MaterialsResponse.StonerWohlfarthOffAstroidClassification

/-!
# Checks of the off-astroid Stoner–Wohlfarth classification (MR-47)

Known answers at the reduced field `(hx, hy) = (1/2, 0)`, inside the astroid:
at `θ = 0` the torque vanishes, the stiffness is `1 + 1/2 = 3/2` and the energy is
`−1/2`, so the easy-axis state is a nondegenerate local minimum. At the transverse
field `(0, 1/2)` the hard-axis direction `θ = π/2` is critical with stiffness
`−1 + 1/2 = −1/2`, so it is a local maximum.
-/

set_option autoImplicit false

open Real

namespace Coelestis.MaterialsResponse

example : swTorque (1 / 2) 0 0 = 0 ∧ swStiffness (1 / 2) 0 0 = 3 / 2 ∧
    swEnergy (1 / 2) 0 0 = -1 / 2 := by
  refine ⟨by simp [swTorque], by norm_num [swStiffness], by norm_num [swEnergy]⟩

/-- The field `(1/2, 0)` is off the astroid, so the critical point is nondegenerate. -/
example : swStiffness (1 / 2) 0 0 ≠ 0 :=
  sw_critical_nondegenerate_off_astroid (by norm_num) (by simp [swTorque])

example : IsLocalMin (swEnergy (1 / 2) 0) 0 :=
  sw_critical_pos_stiffness_isLocalMin (by simp [swTorque]) (by norm_num [swStiffness])

example : swTorque 0 (1 / 2) (π / 2) = 0 ∧ swStiffness 0 (1 / 2) (π / 2) = -1 / 2 := by
  refine ⟨by simp [swTorque], by norm_num [swStiffness]⟩

example : IsLocalMax (swEnergy 0 (1 / 2)) (π / 2) :=
  sw_critical_neg_stiffness_isLocalMax (by simp [swTorque]) (by norm_num [swStiffness])

end Coelestis.MaterialsResponse
