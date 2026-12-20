import Coelestis.AdvancedQuantum.LevinsonConditional

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.AdvancedQuantum

example :
    ((2 : ℕ) : ℝ) * Real.pi - 0 = ((2 : ℕ) : ℝ) * Real.pi := by ring

example (phase : ℝ → ℝ) (boundStates : ℕ)
    (hContinuous : ContinuousOn phase (Ioi 0))
    (hShortRange : Prop) (hShortRangeAssumed : hShortRange)
    (hNoHalfBound : Prop) (hNoHalfBoundAssumed : hNoHalfBound)
    (phaseZero phaseInfinity : ℝ)
    (hThreshold : Tendsto phase (𝓝[>] (0 : ℝ))
      (𝓝 ((boundStates : ℝ) * Real.pi)))
    (hHighEnergy : Tendsto phase atTop (𝓝 0))
    (hThresholdValue : phaseZero = (boundStates : ℝ) * Real.pi)
    (hHighEnergyValue : phaseInfinity = 0) :
    phaseZero - phaseInfinity = (boundStates : ℝ) * Real.pi := by
  exact levinson_phase_count_conditional phase boundStates hContinuous
    hShortRange hShortRangeAssumed hNoHalfBound hNoHalfBoundAssumed
    phaseZero phaseInfinity hThreshold hHighEnergy hThresholdValue hHighEnergyValue

end Coelestis.AdvancedQuantum
