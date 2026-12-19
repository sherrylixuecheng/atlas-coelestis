import Coelestis.Elasticity.PeierlsSampledMisfit

/-! EA-10 · A nonzero sine potential at the center and a zero-amplitude sampled profile. -/

set_option autoImplicit false

namespace Coelestis.Elasticity

example : pnCoreMisfit 1 1 3 0 = 6 := by
  have h : 2 * Real.pi * pnDisregistry 1 1 0 / 1 = Real.pi := by
    simp [pnDisregistry]
    ring
  rw [pnCoreMisfit, h, Real.cos_pi]
  norm_num

example (x : ℝ) : pnSampledMisfit 1 1 0 x = 0 := by
  rw [pn_sampled_misfit_profile 1 1 0 x (by norm_num) (by norm_num)]
  simp

end Coelestis.Elasticity
