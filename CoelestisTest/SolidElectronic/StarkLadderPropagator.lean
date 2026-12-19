import Coelestis.SolidElectronic.StarkLadderPropagator

/-! BS-18 · Bloch-period recurrence for a general lattice vector at zero site energy. -/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

example (ψ : StarkL2) :
    starkHilbertEvolve 0 1 1 1 (blochPeriod 1 1) (by norm_num) ψ = ψ := by
  simpa [starkPhase_blochPeriod_eq_one 1 1 (by norm_num) (by norm_num),
    stark_hilbert_evolve_zero] using
    stark_hilbert_add_blochPeriod 0 1 1 1 0 (by norm_num) (by norm_num) ψ

end Coelestis.SolidElectronic
