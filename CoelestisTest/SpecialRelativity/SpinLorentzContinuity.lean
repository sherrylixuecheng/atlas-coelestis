import Coelestis.SpecialRelativity.SpinLorentzContinuity

set_option autoImplicit false

namespace Coelestis.SpecialRelativity

open Matrix MatrixGroups Lorentz Lorentz.SL2C

noncomputable section

local instance : TopologicalSpace SL(2, ℂ) :=
  TopologicalSpace.induced (fun M : SL(2, ℂ) => M.1) inferInstance

example : ContinuousAt (fun M : SL(2, ℂ) => toRestrictedLorentzGroup M) 1 :=
  spin_lorentz_map_continuous.continuousAt

example : toRestrictedLorentzGroup (1 : SL(2, ℂ)) = 1 := map_one _

end

end Coelestis.SpecialRelativity
