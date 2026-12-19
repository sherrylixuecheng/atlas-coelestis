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
