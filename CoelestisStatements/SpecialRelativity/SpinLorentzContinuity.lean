import CoelestisShared.Physlib.Relativity
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-!
# Continuity of the spin–Lorentz map (SR-19)

The imported Pauli trace formula expresses each real matrix entry as the real
part of a polynomial in the SL(2,C) entries and their complex conjugates.
The group map is therefore continuous in the subspace topology.
-/

set_option autoImplicit false

namespace Coelestis.SpecialRelativity

open Matrix MatrixGroups Lorentz Lorentz.SL2C

noncomputable section

/-- The restricted Lorentz image varies continuously with the spin matrix. -/
theorem spin_lorentz_map_continuous :
    letI : TopologicalSpace SL(2, ℂ) :=
      TopologicalSpace.induced (fun M : SL(2, ℂ) => M.1) inferInstance
    Continuous (fun M : SL(2, ℂ) => toRestrictedLorentzGroup M) := by
  sorry

end

end Coelestis.SpecialRelativity
