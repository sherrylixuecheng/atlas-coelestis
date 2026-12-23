import Coelestis.CondensedMatter.HaldaneDiracConeFlux

set_option autoImplicit false
namespace Coelestis.CondensedMatter

open Filter
open scoped Topology

example : Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, diracConeRadialBerry 1 r)
    atTop (𝓝 (1 / 2)) := by
  simpa using dirac_cone_total_flux 1 (by norm_num)

example : diracConeRadialBerry 1 0 = 0 := by simp [diracConeRadialBerry]

end Coelestis.CondensedMatter

open Coelestis.CondensedMatter Filter Matrix
open scoped Topology

-- Negative mass m = -3: total flux -1/2; disk flux at m = 3, R = 4 is 1/2 - 3/10 = 1/5.
example : Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, diracConeRadialBerry (-3) r)
    atTop (𝓝 (-(1 / 2))) := by
  have h := dirac_cone_total_flux (-3) (by norm_num)
  norm_num at h
  exact h

example : (∫ r in (0 : ℝ)..4, diracConeRadialBerry 3 r) = 1 / 5 := by
  rw [dirac_cone_disk_flux 3 4 (by norm_num)]
  rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num
