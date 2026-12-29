import Coelestis.SoftMatter.HelfrichSphereRadialStability

/-! PS-20 radial checks. For moduli and spontaneous curvature one, tension
one, and exterior-minus-interior pressure minus one, radii one and two
are the two distinct stationary radii. A second example at the fold
checks a nonzero finite cubic energy increment. -/

open Filter
open scoped Topology

namespace CoelestisTest.SoftMatter

open Coelestis.SoftMatter

set_option autoImplicit false

example (r : ℝ) (hr : 0 < r) :
    deriv (helfrichSphereRadialEnergy 1 1 1 1 (-1)) r = 0 ↔ r = 1 ∨ r = 2 := by
  have h := helfrich_sphere_negative_pressure_radial_branches 1 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h
  have hStat := h.2.2.1 r hr
  norm_num at hStat
  exact hStat

example :
    helfrichSphereRadialEnergy 1 1 1 1 (-9 / 8) 2 -
      helfrichSphereRadialEnergy 1 1 1 1 (-9 / 8) (4 / 3) = -4 * Real.pi / 9 := by
  have hr : (0 : ℝ) < 4 / 3 := by norm_num
  have hStat : deriv (helfrichSphereRadialEnergy 1 1 1 1 (-9 / 8)) (4 / 3) = 0 :=
    (helfrich_sphere_radial_stationary_iff 1 1 1 1 (-9 / 8) hr).mpr (by norm_num)
  rw [helfrich_sphere_radial_fold_increment 1 1 1 1 (-9 / 8) (4 / 3) 2 hr
    (by norm_num) hStat (by norm_num)]
  ring

end CoelestisTest.SoftMatter
