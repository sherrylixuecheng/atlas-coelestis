import Coelestis.QuantumDynamics.EhrenfestDynamics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# QD-16 · A coupled Ehrenfest trajectory

For unit mass and `H(q) = q I` on ℂ, a unit electronic state gives constant force `-1`.
The solution from zero position and momentum has `q(t) = -t²/2`, `p(t) = -t`, and
`ψ(t) = exp(i t³/6)`. The kinetic and electronic energies cancel as the nucleus accelerates.
-/

namespace CoelestisTest.QuantumDynamics

open Coelestis.QuantumDynamics
open Set
open scoped InnerProductSpace

private noncomputable def affineHamiltonian : ℝ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℂ ℂ)

private noncomputable def position (t : ℝ) : ℝ := -t ^ 2 / 2

private noncomputable def state (t : ℝ) : ℂ := Complex.exp (((t ^ 3 / 6 : ℝ) : ℂ) * Complex.I)

private lemma affineHamiltonian_apply (q : ℝ) (z : ℂ) :
    affineHamiltonian q z = (q : ℂ) * z := by
  simp [affineHamiltonian, Complex.real_smul]

private lemma affineHamiltonian_symmetric (q : ℝ) :
    (affineHamiltonian q).toLinearMap.IsSymmetric := by
  intro z w
  change ⟪affineHamiltonian q z, w⟫_ℂ = ⟪z, affineHamiltonian q w⟫_ℂ
  simp [affineHamiltonian_apply, RCLike.inner_apply]
  ring

private lemma state_norm (t : ℝ) : ‖state t‖ = 1 := by
  rw [state, Complex.norm_exp, Complex.mul_re, Complex.ofReal_im, Complex.I_re]
  simp

private lemma state_energy (q t : ℝ) :
    (⟪state t, affineHamiltonian q (state t)⟫_ℂ).re = q := by
  rw [affineHamiltonian_apply, ← smul_eq_mul, inner_smul_right, Complex.re_ofReal_mul]
  change q * RCLike.re ⟪state t, state t⟫_ℂ = q
  rw [inner_self_eq_norm_sq, state_norm, one_pow, mul_one]

private lemma coupledTrajectory :
    IsEhrenfestSolution affineHamiltonian (fun _ => affineHamiltonian) 1 0 1
      position (fun t => -t) (fun _ => -1) state := by
  refine ⟨by norm_num, fun t _ => ⟨affineHamiltonian.hasFDerivAt, ?_, ?_, ?_, ?_⟩⟩
  · have hd := ((hasDerivAt_pow 2 t).neg.div_const 2).hasDerivWithinAt (s := Icc 0 1)
    convert hd using 1
    · rfl
    · norm_num
      ring
  · exact (hasDerivAt_id t).neg.hasDerivWithinAt
  · have hd := ((((hasDerivAt_pow 3 t).div_const 6).ofReal_comp).mul_const Complex.I).cexp
    apply HasDerivAt.hasDerivWithinAt
    convert hd using 1
    · rfl
    · rw [affineHamiltonian_apply]
      norm_num [state, position, Complex.ofReal_div, Complex.ofReal_pow, smul_eq_mul]
      ring
  · intro u
    change ⟪(-1 : ℝ), u⟫_ℝ = -(⟪state t, affineHamiltonian u (state t)⟫_ℂ).re
    rw [state_energy, Real.inner_apply, neg_one_mul]

/-- The witness is normalized, has nonzero force, and moves from its initial position. -/
example : ‖state 0‖ = 1 ∧ position 1 ≠ position 0 ∧
    IsEhrenfestSolution affineHamiltonian (fun _ => affineHamiltonian) 1 0 1
      position (fun t => -t) (fun _ => -1) state := by
  exact ⟨state_norm 0, by norm_num [position], coupledTrajectory⟩

/-- The coupled trajectory has total energy zero even after it gains kinetic energy. -/
example (t : ℝ) (ht : t ∈ Icc 0 1) :
    ehrenfestEnergy affineHamiltonian 1 (position t) (-t) (state t) = 0 := by
  rw [ehrenfest_energy_conserved (fun t _ => affineHamiltonian_symmetric (position t))
    coupledTrajectory t ht]
  norm_num [ehrenfestEnergy, state_energy, position]

/-- Known answer at the endpoint `t = 1`: kinetic energy `1/2` and electronic energy `-1/2`
cancel, as energy conservation from the initial value `0` requires. -/
example : ehrenfestEnergy affineHamiltonian 1 (position 1) (-1) (state 1) = 0 := by
  rw [ehrenfest_energy_conserved (fun t _ => affineHamiltonian_symmetric (position t))
    coupledTrajectory 1 ⟨zero_le_one, le_rfl⟩]
  norm_num [ehrenfestEnergy, state_energy, position]

example : (1 : ℝ)⁻¹ / 2 * ‖(-1 : ℝ)‖ ^ 2 = 1 / 2 ∧
    (⟪state 1, affineHamiltonian (position 1) (state 1)⟫_ℂ).re = -1 / 2 := by
  refine ⟨by norm_num, ?_⟩
  rw [state_energy]
  norm_num [position]

/-- Norm conservation applied at the concrete time `t = 1/2`. -/
example : ‖state (1 / 2)‖ = ‖state 0‖ :=
  ehrenfest_norm_conserved (fun t _ => affineHamiltonian_symmetric (position t))
    coupledTrajectory (1 / 2) ⟨by norm_num, by norm_num⟩

end CoelestisTest.QuantumDynamics
