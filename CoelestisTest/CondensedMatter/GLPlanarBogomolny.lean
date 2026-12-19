import Coelestis.CondensedMatter.GLPlanarBogomolny

set_option autoImplicit false

namespace Coelestis.CondensedMatter

-- The first-order relations admit a nonzero gradient and give the exact threshold.
example :
    glPlanarDensity (1 / Real.sqrt 2) 1 (-1) (Real.sqrt 2) 0 +
      Real.sqrt 2 * (0 * 1 ^ 2 + 2 * Real.sqrt 2 * 1 * (-1)) = 0 := by
  have hκ : 0 < 1 / Real.sqrt 2 := by positivity
  exact (glPlanarDensity_bps_sign _ _ _ _ _ hκ (by norm_num) (by norm_num)
    (by ring)).2.1.mpr rfl

-- The normalized normal state at the thermodynamic critical field has zero excess.
example (κ : ℝ) : glPlanarDensity κ 0 0 0 (1 / Real.sqrt 2) = 0 := by
  have hRoot : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hNe : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  simp [glPlanarDensity, hRoot, hNe]
  norm_num

end Coelestis.CondensedMatter
