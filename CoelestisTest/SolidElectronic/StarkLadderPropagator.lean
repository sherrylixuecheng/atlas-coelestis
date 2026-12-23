import Coelestis.SolidElectronic.StarkLadderPropagator

/-! BS-17 · Bloch-period recurrence for a general lattice vector at zero site energy. -/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

example (ψ : StarkL2) :
    starkHilbertEvolve 0 1 1 1 (blochPeriod 1 1) (by norm_num) ψ = ψ := by
  simpa [starkPhase_blochPeriod_eq_one 1 1 (by norm_num) (by norm_num),
    stark_hilbert_evolve_zero] using
    stark_hilbert_add_blochPeriod 0 1 1 1 0 (by norm_num) (by norm_num) ψ

/-- Non-zero site energy `E₀ = 5`, hopping `3`, field `Δ = -2`, `ħ = 1/2`: one Bloch period
multiplies the evolved state by the rung-zero phase, and the evolution is norm preserving. -/
example (ψ : StarkL2) :
    starkHilbertEvolve 5 3 (-2) (1 / 2) (1 + blochPeriod (1 / 2) (-2)) (by norm_num) ψ =
      starkPhase 5 (-2) (1 / 2) 0 (blochPeriod (1 / 2) (-2)) •
        starkHilbertEvolve 5 3 (-2) (1 / 2) 1 (by norm_num) ψ ∧
    ‖starkHilbertEvolve 5 3 (-2) (1 / 2) 1 (by norm_num) ψ‖ = ‖ψ‖ :=
  ⟨stark_hilbert_add_blochPeriod 5 3 (-2) (1 / 2) 1 (by norm_num) (by norm_num) ψ,
    stark_hilbert_evolve_norm 5 3 (-2) (1 / 2) 1 (by norm_num) ψ⟩

end Coelestis.SolidElectronic
