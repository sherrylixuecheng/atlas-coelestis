import Coelestis.CondensedMatter.HaldaneDiracConeFlux
set_option autoImplicit false
open Filter MeasureTheory Set intervalIntegral
open scoped Topology
namespace Coelestis.CondensedMatter
/-- Human reference: Haldane, Phys. Rev. Lett. 61 (1988), 2015,
https://doi.org/10.1103/PhysRevLett.61.2015.  This assembly proves the
continuum massive-Dirac half-flux limit; identifying it with a lattice valley
Chern number remains outside scope. -/
theorem haldane_dirac_parent_flux (m : ℝ) (hm : m ≠ 0) :
    Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, diracConeRadialBerry m r)
      atTop (𝓝 (m / (2 * |m|))) :=
  dirac_cone_total_flux m hm
end Coelestis.CondensedMatter
