import Coelestis.SolidElectronic.VanHoveChain

set_option autoImplicit false

namespace Coelestis.SolidElectronic

/-- The middle of the band realizes the interior derivative hypotheses at unit hopping. -/
example : HasDerivAt (chainIntegratedDOS 1) (chainDOS 1 0) 0 :=
  hasDerivAt_chainIntegratedDOS (by norm_num) (by norm_num) (by norm_num)

/-- At zero energy exactly half of the zone's states have been filled. -/
example : chainIntegratedDOS 1 0 = 1 / 2 := by
  rw [chainIntegratedDOS_eq (by norm_num) (by norm_num) (by norm_num)]
  simp only [neg_zero, zero_div, Real.arccos_zero]
  field_simp [Real.pi_ne_zero]

end Coelestis.SolidElectronic
