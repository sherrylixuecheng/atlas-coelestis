import Coelestis.MaterialsResponse.DirectGapAbsorptionEdge

/-!
# Tests for the direct-gap absorption edge (MR-35)

1. **Known answer**: at `k = 0` the transition energy is the gap, `E_c(0) − E_v(0) = E_g`.
2. **Known answer**: equal masses `m_e = m_h = 1` give `μ = 1/2`.
3. **Known answer**: with `m_e = m_h = ħ = 1`, `E_g = 0`, the joint density of states at `E = 1`
   is `1/(2π²)`, and it vanishes below the gap.
4. **Known answer**: below the gap no `k`-state is counted (`E_g = 1`, `E = 0`).
5. **The hypotheses of the headline hold together**: `m_e = m_h = ħ = 1`, `K = 1` and the
   golden-rule absorption `α ω = N_J'(ħω)`; the headline then gives `α(1) > 0` above a zero gap
   and `α(0) = 0` below a unit gap.
6. **Theorems applied**: the closed count at `E = 1` above a zero gap is `1/(3π²)`, its
   derivative there is the joint density `1/(2π²)`, and the reduced-mass form of the
   transition energy at `|k| = 0` returns the gap.
-/

set_option autoImplicit false

namespace CoelestisTest.MaterialsResponse

open Coelestis.MaterialsResponse Real MeasureTheory

private theorem transition_energy_at_zero (Eg me mh hbar : ℝ) :
    conductionBandEnergy Eg me hbar 0 - valenceBandEnergy mh hbar 0 = Eg := by
  simp [conductionBandEnergy, valenceBandEnergy]

private theorem reducedMass_equal : bandReducedMass 1 1 = 1 / 2 := by
  norm_num [bandReducedMass]

private theorem jdos_unit : jointDensityOfStates 0 1 1 1 1 = 1 / (2 * π ^ 2) := by
  have h : (2 * bandReducedMass 1 1 / (1 : ℝ) ^ 2) = 1 := by norm_num [bandReducedMass]
  simp only [jointDensityOfStates, h, Real.one_rpow, sub_zero, Real.sqrt_one, mul_one]

private theorem jdos_below_gap : jointDensityOfStates 1 1 1 1 0 = 0 := by
  simp [jointDensityOfStates, Real.sqrt_eq_zero']

private theorem jointStateCount_below_gap : jointStateCount 1 1 1 1 0 = 0 := by
  have hEmpty : {k : EuclideanSpace ℝ (Fin 3) |
      conductionBandEnergy 1 1 1 k - valenceBandEnergy 1 1 k ≤ 0} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
      conductionBandEnergy, valenceBandEnergy]
    have hk : 0 ≤ ‖k‖ ^ 2 := by positivity
    linarith
  rw [jointStateCount, hEmpty]
  simp

/-- The reduced-mass form of the transition energy, at `k = 0`, returns the gap `E_g = 1`. -/
example : conductionBandEnergy 1 1 1 0 - valenceBandEnergy 1 1 0 = 1 := by
  rw [conduction_sub_valence one_pos one_pos]
  simp

/-- The count below the gap vanishes by the theorem. -/
example : jointStateCount 1 1 1 1 0 = 0 := jointStateCount_of_lt one_pos one_pos one_pos

/-- Closed count above a zero gap at `E = 1`: `(2 μ E/ħ²)^{3/2}/(3π²) = 1/(3π²)`. -/
example : jointStateCount 0 1 1 1 1 = 1 / (3 * π ^ 2) := by
  rw [jointStateCount_of_le one_pos one_pos one_pos zero_le_one]
  have h : (2 * bandReducedMass 1 1 * (1 - 0) / (1 : ℝ) ^ 2) = 1 := by
    norm_num [bandReducedMass]
  rw [h, Real.one_rpow]

/-- The derivative of the count at `E = 1` is the joint density `1/(2π²)`. -/
example : HasDerivAt (jointStateCount 0 1 1 1) (1 / (2 * π ^ 2)) 1 := by
  rw [← jdos_unit]
  exact hasDerivAt_jointStateCount one_pos one_pos one_pos 1

/-- Headline above a zero gap: with `K = 1`, absorption at `ω = 1` is positive. -/
example : 0 < deriv (jointStateCount 0 1 1 1) (1 * 1) :=
  (direct_gap_absorption_edge (Eg := 0) one_pos one_pos one_pos (fun _ => 1)
    (fun ω => deriv (jointStateCount 0 1 1 1) (1 * ω)) (fun _ => (one_mul _).symm)).2.2 1
    (by norm_num) one_pos

/-- Headline below a unit gap: absorption at `ω = 0` vanishes. -/
example : deriv (jointStateCount 1 1 1 1) (1 * 0) = 0 :=
  (direct_gap_absorption_edge (Eg := 1) one_pos one_pos one_pos (fun _ => 1)
    (fun ω => deriv (jointStateCount 1 1 1 1) (1 * ω)) (fun _ => (one_mul _).symm)).1 0
    (by norm_num)

end CoelestisTest.MaterialsResponse
