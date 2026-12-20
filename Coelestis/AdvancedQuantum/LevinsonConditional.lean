import CoelestisStatements.AdvancedQuantum.LevinsonConditional

/-! Proof of QA-67.  All scattering and spectral information is supplied as
explicit hypotheses; this file only closes the stated phase-count assembly. -/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.AdvancedQuantum

theorem levinson_phase_count_conditional
    (phase : ℝ → ℝ) (boundStates : ℕ)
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
  rw [hThresholdValue, hHighEnergyValue]
  ring

end Coelestis.AdvancedQuantum
