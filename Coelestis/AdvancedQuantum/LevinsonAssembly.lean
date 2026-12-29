import Coelestis.AdvancedQuantum.JostPhaseShift
import Coelestis.AdvancedQuantum.JostPartialWaveOneHighEnergy
import Coelestis.AdvancedQuantum.JostPartialWaveBridge
import Coelestis.AdvancedQuantum.JostExponentialDecay
import Coelestis.AdvancedQuantum.JostExponentialDecayLevinson
import Coelestis.AdvancedQuantum.JostShortRangeLevinson
import Coelestis.AdvancedQuantum.JostShortRangeExceptional

/-!
# QA-07 · Levinson assembly

Collects the existing results on Levinson's theorem for a real continuous potential supported in
`[0, R]`: the s-wave high-energy limit, winding count and phase-shift form (`JostHighEnergy`,
`JostLevinson`, `JostPhaseShift`), the abstract counting step with a threshold zero of any order
(`LevinsonThresholdOrder`), the explicit `ℓ = 1` chain (`JostPartialWaveOne`, `…Zeros`,
`…HighEnergy`), the general chain for every `ℓ ≥ 1` (`JostPartialWaveL`) with the bridge between
the two at `ℓ = 1` (`JostPartialWaveBridge`), the s-wave Jost function of an exponentially
decaying potential (`JostExponentialDecay`), and the s-wave Levinson theorem for exponentially decaying
potentials (`JostExponentialDecayLevinson`), for short-range potentials with `∫ r|V| < ∞` in the
non-exceptional case (`JostShortRangeLevinson`), and with the extra hypothesis `∫ r²|V| < ∞` including
the exceptional case (`JostShortRangeExceptional`). The imported modules state the assumptions and
contain the component arguments and tests.
-/
