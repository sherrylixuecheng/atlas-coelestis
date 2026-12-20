import Coelestis.CriticalPhenomena.PeierlsCut
set_option autoImplicit false
namespace Coelestis.CriticalPhenomena
/-! Human reference: Peierls, Helv. Phys. Acta 15 (1936), 529. This assembly
formalizes the finite fixed-cut probability estimate; contour counting and
the infinite-volume spontaneous-magnetization conclusion remain open. -/
theorem peierls_parent_fixed_cut : _ := by
  exact peierlsCutProbability_le
end Coelestis.CriticalPhenomena
