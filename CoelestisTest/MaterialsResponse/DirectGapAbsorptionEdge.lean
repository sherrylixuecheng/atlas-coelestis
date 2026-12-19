import Coelestis.MaterialsResponse.DirectGapAbsorptionEdge

/-!
# Tests for the direct-gap absorption edge

1. **Known answer**: at `k = 0` the transition energy is the gap, `E_c(0) − E_v(0) = E_g`.
2. **Known answer**: equal masses `m_e = m_h = 1` give `μ = 1/2`.
3. **Known answer**: with `m_e = m_h = ħ = 1`, `E_g = 0`, the joint density of states at `E = 1`
   is `1/(2π²)`, and it vanishes below the gap.
4. **Known answer**: below the gap no `k`-state is counted (`E_g = 1`, `E = 0`).
5. **The hypotheses of the headline hold together**: `m_e = m_h = ħ = 1` and the golden-rule
   absorption `α ω = K ω · N_J'(ħω)` for any prefactor `K`.

Only definitions are exercised.
-/

set_option autoImplicit false

namespace CoelestisTest.MaterialsResponse

open Coelestis.MaterialsResponse Real MeasureTheory

theorem transition_energy_at_zero (Eg me mh hbar : ℝ) :
    conductionBandEnergy Eg me hbar 0 - valenceBandEnergy mh hbar 0 = Eg := by
  simp [conductionBandEnergy, valenceBandEnergy]

theorem reducedMass_equal : bandReducedMass 1 1 = 1 / 2 := by
  norm_num [bandReducedMass]

theorem jdos_unit : jointDensityOfStates 0 1 1 1 1 = 1 / (2 * π ^ 2) := by
  have h : (2 * bandReducedMass 1 1 / (1 : ℝ) ^ 2) = 1 := by norm_num [bandReducedMass]
  simp only [jointDensityOfStates, h, Real.one_rpow, sub_zero, Real.sqrt_one, mul_one]

theorem jdos_below_gap : jointDensityOfStates 1 1 1 1 0 = 0 := by
  simp [jointDensityOfStates, Real.sqrt_eq_zero']

theorem jointStateCount_below_gap : jointStateCount 1 1 1 1 0 = 0 := by
  have hEmpty : {k : EuclideanSpace ℝ (Fin 3) |
      conductionBandEnergy 1 1 1 k - valenceBandEnergy 1 1 k ≤ 0} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
      conductionBandEnergy, valenceBandEnergy]
    have hk : 0 ≤ ‖k‖ ^ 2 := by positivity
    linarith
  rw [jointStateCount, hEmpty]
  simp

/-- Non-vacuity of the headline hypotheses for unit masses and `ħ = 1`. -/
theorem headline_hypotheses_hold (K : ℝ → ℝ) :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      ∀ ω, (fun ω => K ω * deriv (jointStateCount 1 1 1 1) (1 * ω)) ω =
        K ω * deriv (jointStateCount 1 1 1 1) (1 * ω) :=
  ⟨one_pos, one_pos, one_pos, fun _ => rfl⟩

end CoelestisTest.MaterialsResponse
