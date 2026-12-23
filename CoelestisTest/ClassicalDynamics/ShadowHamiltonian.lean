import Coelestis.ClassicalDynamics.ShadowHamiltonian

/-!
# Tests for MD-04 · Shadow Hamiltonian of velocity Verlet for the harmonic oscillator

1. **The hypotheses can hold together** (the statements are not vacuous): `ω = 1`, `h = 1` satisfies
   both `h²ω² < 4` and `h²ω² ≤ 2`, and the start `(q, p) = (1, 0)` has positive energy.
2. **Known answer**: with `ω = 1`, `h = 1`, one step from `(1, 0)` gives `q₁ = 1/2`, `p₁ = −3/4`
   (from `q' = (1 − x/2) q + h p`, `p' = (1 − x/2) p − hω²(1 − x/4) q`, `x = 1`). The true energy
   moves from `1/2` to `(9/16 + 1/4)/2 = 13/32`, while the shadow energy `p²/2 + (3/8) q²` is
   `3/8` both before and after.
3. **The true energy is not conserved**, so the shadow energy is the nontrivial invariant.
-/

namespace Coelestis.ClassicalDynamics.Test

open ChemPaperLib.ComputationalChemistry.MolecularDynamics

/-- Start at unit displacement, at rest. -/
private noncomputable def z0 : Phase (Fin 1) := (fun _ => 1, fun _ => 0)

/-- Test 1: the hypotheses of `energy_error_le` and `energy_error_le_half` can hold, with positive
initial energy. -/
example : (1 : ℝ) ^ 2 * 1 ^ 2 < 4 ∧ (1 : ℝ) ^ 2 * 1 ^ 2 ≤ 2 ∧ 0 < hoEnergy 1 z0 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  simp [hoEnergy, z0]

/-- Test 2a: one step with `ω = h = 1` from `(1, 0)` lands at `(1/2, −3/4)`. -/
private theorem step_z0 : (hoVerlet 1 1 z0).1 0 = 1 / 2 ∧ (hoVerlet 1 1 z0).2 0 = -3 / 4 := by
  simp [hoVerlet, verletStep, kickStep, driftStep, hoForce, z0]
  constructor <;> norm_num

/-- Test 2b: the true energy goes from `1/2` to `13/32`. -/
example : hoEnergy 1 z0 = 1 / 2 ∧ hoEnergy 1 (hoVerlet 1 1 z0) = 13 / 32 := by
  refine ⟨by simp [hoEnergy, z0], ?_⟩
  rw [hoEnergy, step_z0.1, step_z0.2]; norm_num

/-- Test 2c: the shadow energy is `3/8` before and after the step. -/
example : shadowEnergy 1 1 z0 = 3 / 8 ∧ shadowEnergy 1 1 (hoVerlet 1 1 z0) = 3 / 8 := by
  refine ⟨by simp [shadowEnergy, z0]; norm_num, ?_⟩
  rw [shadowEnergy, step_z0.1, step_z0.2]; norm_num

/-- Test 3: the true energy is not conserved by the step. -/
example : hoEnergy 1 (hoVerlet 1 1 z0) ≠ hoEnergy 1 z0 := by
  rw [hoEnergy, hoEnergy, step_z0.1, step_z0.2]; simp [z0]; norm_num

/-- The bound of `energy_error_le` at this point: `|13/32 − 1/2| = 3/32 ≤ (1/3)(1/2) = 1/6`. -/
example : |hoEnergy 1 ((hoVerlet 1 1)^[1] z0) - hoEnergy 1 z0| ≤
    (1 : ℝ) ^ 2 * 1 ^ 2 / (4 - 1 ^ 2 * 1 ^ 2) * hoEnergy 1 z0 :=
  energy_error_le 1 1 (by norm_num) 1 z0

end Coelestis.ClassicalDynamics.Test
