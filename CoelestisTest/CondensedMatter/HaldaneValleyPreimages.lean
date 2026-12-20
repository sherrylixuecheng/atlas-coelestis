import Coelestis.CondensedMatter.HaldaneValleyPreimages

/-!
# CD-14 · Tests for the Haldane valley representatives

The positive valley is in the interior of the fundamental square and maps
to the north pole at zero onsite mass and positive oriented hopping.
The center of the square has planar coefficient `3`.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

example :
    let a := 2 * Real.pi / 3
    let k : ℝ × ℝ := (a, -a)
    haldaneAngleZ 0 1 k / haldaneAngleRadius 0 1 k = 1 := by
  dsimp
  have hp := Real.pi_pos
  have h := haldane_interior_pole_preimages 0 1 (by norm_num)
    (2 * Real.pi / 3, -(2 * Real.pi / 3))
    ⟨by dsimp; linarith, by dsimp; linarith⟩
    ⟨by dsimp; linarith, by dsimp; linarith⟩
  have hNorth := h.1.mpr (by norm_num)
  exact hNorth.2.2

example : haldaneAngleX (0, 0) = 3 := by
  norm_num [haldaneAngleX]

end Coelestis.CondensedMatter
