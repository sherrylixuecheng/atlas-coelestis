import Coelestis.SpecialRelativity.SpinLorentzContinuity

/-!
# SR-19 · Tests for the continuity of the spin–Lorentz map

`spin_lorentz_map_continuous` has no hypotheses; it is applied with the subspace topology
on `SL(2, ℂ)` and specialized to continuity at the identity. Known answer: the identity spin
matrix maps to the identity Lorentz transformation.
-/

set_option autoImplicit false

namespace Coelestis.SpecialRelativity

open Matrix MatrixGroups Lorentz Lorentz.SL2C

noncomputable section

local instance : TopologicalSpace SL(2, ℂ) :=
  TopologicalSpace.induced (fun M : SL(2, ℂ) => M.1) inferInstance

/-- Through the theorem, in the subspace topology. -/
example : Continuous (fun M : SL(2, ℂ) => toRestrictedLorentzGroup M) :=
  spin_lorentz_map_continuous

/-- Through the theorem: continuity at the identity spin matrix. -/
example : ContinuousAt (fun M : SL(2, ℂ) => toRestrictedLorentzGroup M) 1 :=
  spin_lorentz_map_continuous.continuousAt

/-- Known answer: the identity spin matrix gives the identity Lorentz transformation. -/
example : toRestrictedLorentzGroup (1 : SL(2, ℂ)) = 1 := map_one _

end

end Coelestis.SpecialRelativity
