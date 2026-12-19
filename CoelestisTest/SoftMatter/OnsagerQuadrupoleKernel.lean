import Coelestis.SoftMatter.OnsagerQuadrupoleKernel

/-! Concrete checks for the quadrupolar moment of the onsager rod kernel model. -/

set_option autoImplicit false

namespace Coelestis.SoftMatter

example :
    (∫ θ in (0 : ℝ)..Real.pi,
      (2 * (1 : ℝ) ^ 2 * 1 * |Real.sin θ|) * (Real.sin θ / 2) *
        ((3 * Real.cos θ ^ 2 - 1) / 2)) < 0 := by
  rw [onsager_quadrupole_excluded_volume]
  have := Real.pi_pos
  norm_num
  linarith

end Coelestis.SoftMatter
