import Coelestis.NuclearPhysics.ElasticElectronPhaseSpace

/-!
# Tests for NP-21.11–NP-21.14 · laboratory two-body phase space

Known answers: backward scattering (`s = 1`) with `M = E = 1` has elastic energy `E′ = 1/3`,
recoil energy `√(1 + 1 + 1/9 + 2/3) = 5/3`, zero energy defect and radial weight `1/(80 π²)`;
the phase-space limit is `E′²/(16 π² M E) = 1/(144 π²)`.
Witness: `M = E = 2`, `s = 1/2` (scattering angle π/2) satisfy every hypothesis; there
`E′ = 1`, and the Mott limit at `α = 1`, `|F|² = 1` is `1/16`, agreeing with the NP-21 tests of
the supplied numerator and of the Dirac trace.
-/

set_option autoImplicit false

open Coelestis.NuclearPhysics Filter Topology

private lemma backward_recoil : labRecoilEnergy 1 1 1 (1 / 3) = 5 / 3 := by
  unfold labRecoilEnergy
  rw [show (1 : ℝ) ^ 2 + 1 ^ 2 + (1 / 3) ^ 2 - 2 * 1 * (1 / 3) * (1 - 2 * 1) = (5 / 3) ^ 2 by
    norm_num, Real.sqrt_sq (by norm_num)]

/-- Known answer: `E′ = 1/3` is the elastic zero of the energy defect at backward scattering. -/
example : labEnergyDefect 1 1 1 (1 / 3) = 0 := by
  unfold labEnergyDefect
  rw [backward_recoil]
  norm_num

/-- Known answer: the radial weight at the elastic point. -/
example : labRadialWeight 1 1 1 (1 / 3) = 1 / (80 * Real.pi ^ 2) := by
  unfold labRadialWeight
  rw [backward_recoil]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Known answer: the phase-space limit at backward scattering. -/
example : Tendsto (labPhaseSpaceBox 1 1 1) (𝓝[>] 0) (𝓝 (1 / (144 * Real.pi ^ 2))) := by
  convert lab_two_body_phase_space 1 1 1 one_pos one_pos zero_le_one le_rfl using 2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  norm_num

/-- Witness (`M = E = 2`, `s = 1/2`) and known answer: the Mott limit is `1/16`. -/
example : Tendsto (fun ε => (4 * Real.pi * 1) ^ 2 /
        (2 * (2 * 2 * (2 / (1 + 2 * 2 * (1 / 2) / 2)) * (1 / 2))) ^ 2 *
          (1 * elasticChargeNumerator 2 2 (2 / (1 + 2 * 2 * (1 / 2) / 2))
            (2 * 2 * (2 / (1 + 2 * 2 * (1 / 2) / 2)) * (1 / 2))) / (4 * 2 * 2) *
          labPhaseSpaceBox 2 2 (1 / 2) ε) (𝓝[>] 0) (𝓝 (1 / 16)) := by
  convert mott_spin_zero_cross_section_of_phase_space 1 2 2 (1 / 2) 1 two_pos two_pos
    (by norm_num) (by norm_num) using 2
  norm_num
