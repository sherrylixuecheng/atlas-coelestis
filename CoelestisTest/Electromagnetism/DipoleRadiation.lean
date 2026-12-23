import Coelestis.Electromagnetism.DipoleRadiation

/-!
# Tests for EL-12 · Radiated power of an oscillating electric dipole

1. **The hypotheses can hold together** (the statements are not vacuous): `ε₀ = c = r = ω = 1` are
   positive and the coordinate vector `e₀` is a unit direction; the amplitude `d₀ = e₂` is nonzero.
2. **Known answers**:
   - directly from the definition, the displacement at `t = 0` is the amplitude `d₀`;
   - along the dipole axis (`n = d₀ = e₀`) there is no radiation at any time;
   - at a node of the oscillation (`ωt = π/2`, the charge passes through the origin at maximal speed but
     zero acceleration) the instantaneous power is 0;
   - the period average is half the peak power `P(0)`;
   - a unit dipole (`q = ε₀ = c = ω = 1`, `|d₀| = 1`) radiates on average `1/(12π)`.
-/

namespace Coelestis.Electromagnetism.DipoleTest

open Coelestis.Electromagnetism Real
open scoped InnerProductSpace

/-- The unit coordinate vectors of Euclidean 3-space. -/
private noncomputable abbrev e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1

private lemma norm_e (i : Fin 3) : ‖e i‖ = 1 := by simp [e]

/-- Test 1: the hypotheses of the theorems hold together. -/
example : (0 : ℝ) < 1 ∧ ‖e 0‖ = 1 ∧ e 2 ≠ 0 := by
  refine ⟨one_pos, norm_e 0, ?_⟩
  intro h
  have := congrArg (‖·‖) h
  simp at this

/-- Test 2a: at `t = 0` the displacement is the amplitude (from the definition). -/
example (d₀ : EuclideanSpace ℝ (Fin 3)) (ω : ℝ) : dipoleDisplacement d₀ ω 0 = d₀ := by
  simp [dipoleDisplacement]

/-- Test 2b: no radiation along the dipole axis. -/
example (q ω t : ℝ) : dipoleFlux q 1 1 1 (e 0) (e 0) ω t = 0 := by
  rw [dipoleFlux_eq one_pos one_pos one_pos (norm_e 0), InnerProductGeometry.angle_self
    (by simp [e] : e 0 ≠ 0), Real.sin_zero]
  ring

/-- Test 2c: zero power at a node, `ωt = π/2`. -/
example (q : ℝ) (d₀ : EuclideanSpace ℝ (Fin 3)) : dipolePower q 1 1 1 d₀ 1 (π / 2) = 0 := by
  rw [dipolePower_eq one_pos one_pos one_pos, one_mul, Real.cos_pi_div_two]
  ring

/-- Test 2d: the period average is half the peak power. -/
example (q : ℝ) (d₀ : EuclideanSpace ℝ (Fin 3)) :
    dipoleAveragePower q 1 1 1 d₀ 1 = dipolePower q 1 1 1 d₀ 1 0 / 2 := by
  rw [dipoleAveragePower_eq one_pos one_pos one_pos d₀ one_pos,
    dipolePower_eq one_pos one_pos one_pos, mul_zero, Real.cos_zero]
  ring

/-- Test 2e: a unit dipole radiates on average `1/(12π)`. -/
example : dipoleAveragePower 1 1 1 1 (e 0) 1 = 1 / (12 * π) := by
  rw [dipoleAveragePower_eq one_pos one_pos one_pos (e 0) one_pos, one_smul, norm_e]
  ring

end Coelestis.Electromagnetism.DipoleTest
