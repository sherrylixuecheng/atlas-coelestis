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


-- ==== appended: R-EL13 (Claude Opus 5.5 medium, 2026-12-26) ====

/-! Tests of `lw_electricField_eq_coulomb_add_radiation` (EL-13.6) on the oscillating charge
`z(u) = sin u · e₀` (speed at most 1) with `c = 2`, observed from `x = e₀ + e₁` at
`t = π/2 + 1/2`. The retarded time is `π/2`: there the charge is momentarily at rest at `e₀` with
acceleration `−e₀`, so `R = 1` and `n = e₁ ⊥ a`.

3. **The hypotheses can hold together**: Lipschitz bound `1 < 2`, retarded time `π/2`, observer off
   the charge, `z` and `ż` differentiable there, retarded velocity `cos(π/2) e₀ = 0`.
4. **Known answer**: `E = q/(4π ε₀) e₁ + q/(16π ε₀) e₀`, the Coulomb field along `n = e₁` plus a
   radiation field `q/(4π ε₀ c² R) n × (n × a) = q/(16π ε₀) e₀` along `−a`, as computed by hand. -/

private noncomputable def osc (u : ℝ) : EuclideanSpace ℝ (Fin 3) := Real.sin u • e 0

private lemma osc_hasDerivAt (u : ℝ) : HasDerivAt osc (Real.cos u • e 0) u :=
  (Real.hasDerivAt_sin u).smul_const (e 0)

private lemma deriv_osc : deriv osc = fun u => Real.cos u • e 0 :=
  funext fun u => (osc_hasDerivAt u).deriv

private lemma deriv_deriv_osc : deriv (deriv osc) = fun u => -Real.sin u • e 0 := by
  rw [deriv_osc]
  funext u
  exact ((Real.hasDerivAt_cos u).smul_const (e 0)).deriv

private lemma osc_lipschitz : LipschitzWith 1 osc := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun u => (osc_hasDerivAt u).differentiableAt) fun u => ?_
  rw [deriv_osc, ← NNReal.coe_le_coe, coe_nnNorm, norm_smul, norm_e, mul_one, Real.norm_eq_abs]
  exact Real.abs_cos_le_one u

private lemma osc_retarded : lwRetardedTime osc (e 0 + e 1) 2 (π / 2 + 1 / 2) = π / 2 := by
  have h := lwRetardedTime_lwArrivalTime osc (e 0 + e 1) (c := 2) (k := 1) two_pos
    (by norm_num) osc_lipschitz (π / 2)
  have ha : lwArrivalTime osc (e 0 + e 1) 2 (π / 2) = π / 2 + 1 / 2 := by
    simp [lwArrivalTime, osc, Real.sin_pi_div_two]
  rwa [ha] at h

private lemma osc_off : e 0 + e 1 ≠ osc (π / 2) := by
  intro h
  simp [osc, Real.sin_pi_div_two] at h

/-- Test 3: the hypotheses of `lw_electricField_eq_coulomb_add_radiation` hold together. -/
example : ((1 : NNReal) : ℝ) < 2 ∧ LipschitzWith 1 osc ∧
    lwRetardedTime osc (e 0 + e 1) 2 (π / 2 + 1 / 2) = π / 2 ∧ e 0 + e 1 ≠ osc (π / 2) ∧
    DifferentiableAt ℝ osc (π / 2) ∧ DifferentiableAt ℝ (deriv osc) (π / 2) ∧
    deriv osc (π / 2) = 0 := by
  refine ⟨by norm_num, osc_lipschitz, osc_retarded, osc_off,
    (osc_hasDerivAt _).differentiableAt, ?_, ?_⟩
  · rw [deriv_osc]
    exact ((Real.hasDerivAt_cos _).smul_const (e 0)).differentiableAt
  · simp [deriv_osc, Real.cos_pi_div_two]

/-- Test 4: the field of the momentarily resting charge is
`q/(4π ε₀) e₁ + q/(16π ε₀) e₀` (Coulomb along `n = e₁`, radiation along `−a = e₀`). -/
example (q ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    lwElectricField osc (e 0 + e 1) 2 ε₀ q (π / 2 + 1 / 2) =
      (q / (4 * π * ε₀)) • e 1 + (q / (16 * π * ε₀)) • e 0 := by
  have hd2 : DifferentiableAt ℝ (deriv osc) (π / 2) := by
    rw [deriv_osc]
    exact ((Real.hasDerivAt_cos _).smul_const (e 0)).differentiableAt
  rw [lw_electricField_eq_coulomb_add_radiation (k := 1) q two_pos hε₀ (by norm_num) osc_lipschitz
    osc_retarded osc_off (osc_hasDerivAt _).differentiableAt hd2
    (by simp [deriv_osc, Real.cos_pi_div_two])]
  have hR : e 0 + e 1 - osc (π / 2) = e 1 := by simp [osc, Real.sin_pi_div_two]
  rw [hR, norm_e, deriv_deriv_osc]
  ext i
  fin_cases i <;> simp [larmorField, e, crossProduct, Real.sin_pi_div_two]
  ring

end Coelestis.Electromagnetism.Test
