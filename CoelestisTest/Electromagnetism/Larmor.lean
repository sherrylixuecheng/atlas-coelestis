import Coelestis.Electromagnetism.Larmor

/-!
# Tests for EL-13 · Larmor formula

1. **The hypotheses can hold together** (the statements are not vacuous): `ε₀ = c = r = 1` are
   positive, the coordinate vector `e₀` is a unit direction, and `a = e₁` is a nonzero acceleration
   perpendicular to it.
2. **Known answers**, computed directly from the definitions, not through the theorems:
   - observed perpendicular to the acceleration (`n = e₀`, `a = e₁`, `q = ε₀ = c = r = 1`), the
     radiation field is `E = −(1/4π) e₁`: antiparallel to the acceleration, as for a dipole antenna
     seen broadside;
   - observed along the acceleration (`n = a = e₀`) there is no radiation: the field and the flux
     are 0 (`sin θ = 0`);
   - and through the theorems: in this unit system the flux broadside is `1/(16π²)`, and a unit
     charge with unit acceleration radiates `P = 1/(6π)` through a sphere of radius 2.
-/

namespace Coelestis.Electromagnetism.Test

open Coelestis.Electromagnetism Real
open scoped InnerProductSpace

/-- The unit coordinate vectors of Euclidean 3-space. -/
private noncomputable abbrev e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1

private lemma norm_e (i : Fin 3) : ‖e i‖ = 1 := by simp [e]

/-- Test 1: the hypotheses of `larmorFlux_eq` hold together. -/
example : (0 : ℝ) < 1 ∧ ‖e 0‖ = 1 ∧ e 1 ≠ 0 ∧ ⟪e 0, e 1⟫_ℝ = 0 := by
  refine ⟨one_pos, norm_e 0, ?_, ?_⟩
  · intro h
    have := congrArg (‖·‖) h
    simp at this
  · simp [e, EuclideanSpace.inner_single_left]

/-- Test 2a: broadside, the radiation field is `−(1/4π) e₁`. -/
example : larmorField 1 1 1 1 (e 0) (e 1) = -(1 / (4 * π)) • e 1 := by
  ext i
  fin_cases i <;>
    simp [larmorField, e, crossProduct]

/-- Test 2b: along the acceleration the field vanishes ... -/
example (q ε₀ c r : ℝ) : larmorField q ε₀ c r (e 0) (e 0) = 0 := by
  simp [larmorField, cross_self]

/-- ... and so does the energy flux. -/
example (q ε₀ c r : ℝ) : larmorFlux q ε₀ c r (e 0) (e 0) = 0 := by
  simp [larmorFlux, larmorField, poyntingVector, cross_self]

/-- Test 2c: broadside flux `1/(16π²)` for `q = ε₀ = c = r = 1`, `|a| = 1`, `θ = π/2`. -/
example : larmorFlux 1 1 1 1 (e 0) (e 1) = 1 / (16 * π ^ 2) := by
  have hne : e 1 ≠ 0 := by
    intro h
    have := congrArg (‖·‖) h
    simp at this
  have hang : InnerProductGeometry.angle (e 0) (e 1) = π / 2 :=
    InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _ |>.mp
      (by simp [e, EuclideanSpace.inner_single_left])
  rw [larmorFlux_eq one_pos one_pos one_pos (norm_e 0) hne, hang, Real.sin_pi_div_two, norm_e]
  ring

/-- Test 2d: a unit charge with unit acceleration radiates `1/(6π)` through a sphere of radius 2. -/
example : larmorPower 1 1 1 2 (e 0) = 1 / (6 * π) := by
  rw [larmor_power one_pos one_pos two_pos, norm_e]
  ring

end Coelestis.Electromagnetism.Test
