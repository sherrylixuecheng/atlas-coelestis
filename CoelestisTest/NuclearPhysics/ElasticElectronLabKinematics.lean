import Coelestis.NuclearPhysics.ElasticElectronLabKinematics

/-!
# Tests for NP-21.15–NP-21.16 and their helpers · lab four-momenta joining trace and phase space

Witness: `M = E = 2`, `s = 1/2` (θ = π/2). Then `E′ = 2/(1 + 2·2·½/2) = 1`, the scattered momentum
is `(1, 1, 0, 0)` — the same four-momenta as the NP-21.4–NP-21.10 tests — and `k·k′ = 2`.
Known answers: the coordinates of `k′`; `k·k′ = 2`; the recoil is on shell at `x = 1` and off shell
at `x = 2`; the energy defect vanishes at `x = 1`. The hypotheses of the composite theorems
NP-21.15/NP-21.16 hold together at these values.
-/

set_option autoImplicit false

open Coelestis.NuclearPhysics
open scoped Lorentz.Vector

/-- Known answer: at `s = 1/2`, `x = 1` the scattered momentum is `(1, 1, 0, 0)`. -/
example : labScatteredMomentum (1 / 2) 1 = labFourVector 1 1 0 0 := by
  have hRoot : Real.sqrt (1 / 2 * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  unfold labScatteredMomentum
  rw [hRoot]
  norm_num

/-- Known answer: `k·k′ = 2Exs = 2` at `E = 2`, `x = 1`, `s = 1/2`. -/
example : ⟪labBeamMomentum 2, labScatteredMomentum (1 / 2) 1⟫ₘ = 2 := by
  rw [(lab_four_momenta_invariants 2 2 (1 / 2) 1 (by norm_num) (by norm_num)).2.2.2.2.2]
  norm_num

/-- Witness and known answer: the recoil is on shell at the elastic energy `x = 1`. -/
example : ⟪labBeamMomentum 2 + labTargetMomentum 2 - labScatteredMomentum (1 / 2) 1,
      labBeamMomentum 2 + labTargetMomentum 2 - labScatteredMomentum (1 / 2) 1⟫ₘ = 2 ^ 2 :=
  (lab_recoil_on_shell_iff 2 2 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2 (by norm_num)

/-- Known answer: at `x = 2` (no recoil energy loss) the recoil is off shell. -/
example : ⟪labBeamMomentum 2 + labTargetMomentum 2 - labScatteredMomentum (1 / 2) 2,
      labBeamMomentum 2 + labTargetMomentum 2 - labScatteredMomentum (1 / 2) 2⟫ₘ ≠ 2 ^ 2 := by
  intro hOnShell
  have hx := (lab_recoil_on_shell_iff 2 2 (1 / 2) 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 hOnShell
  norm_num at hx

/-- Known answer: the phase-space energy defect vanishes at the same `x = 1`. -/
example : labEnergyDefect 2 2 (1 / 2) 1 = 0 :=
  (lab_energy_defect_eq_zero_iff 2 2 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2 (by norm_num)

/-- Witness: the hypotheses of the composite Mott theorem hold together. -/
example := mott_spin_zero_cross_section_of_lab_kinematics 1 2 2 (1 / 2) 1 (by norm_num)
  (by norm_num) (by norm_num) (by norm_num)

/-- Witness: the hypotheses of the composite Rosenbluth theorem hold together. -/
example := rosenbluth_spin_half_cross_section_of_lab_kinematics 1 2 2 (1 / 2) 1 1 (by norm_num)
  (by norm_num) (by norm_num) (by norm_num)
