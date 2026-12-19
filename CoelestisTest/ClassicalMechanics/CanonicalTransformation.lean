import Coelestis.ClassicalMechanics.CanonicalTransformation

/-!
# Tests for CM-48 (canonical transformations preserve Hamilton's equations)

* Known answers: the sign convention of `SolvesCanonicalHamilton` is `q̇ = ∂H/∂p`, `ṗ = -∂H/∂q`;
  the gradient of a constant Hamiltonian is zero; the Jacobian of the identity is `1`.
* Non-vacuity: a solution exists (rest point of the zero Hamiltonian), `J` is a non-trivial
  symplectic matrix, and the identity diffeomorphism satisfies every hypothesis of the
  nonlinear theorem.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Matrix

/-- Known answer: the velocity `-(J g)` has `q`-component `g_p` (so `q̇ = ∂H/∂p`). -/
example (g : (Fin 1 ⊕ Fin 1) → ℝ) : (-(J (Fin 1) ℝ *ᵥ g)) (Sum.inl 0) = g (Sum.inr 0) := by
  simp [J, fromBlocks_mulVec, Matrix.neg_mulVec]

/-- Known answer: the velocity `-(J g)` has `p`-component `-g_q` (so `ṗ = -∂H/∂q`). -/
example (g : (Fin 1 ⊕ Fin 1) → ℝ) : (-(J (Fin 1) ℝ *ᵥ g)) (Sum.inr 0) = -g (Sum.inl 0) := by
  simp [J, fromBlocks_mulVec]

/-- Known answer: a constant Hamiltonian has zero phase gradient. -/
theorem phaseGrad_const_test (c : (Fin 1 ⊕ Fin 1) → ℝ) :
    phaseGrad (fun _ : (Fin 1 ⊕ Fin 1) → ℝ => (0 : ℝ)) c = 0 := by
  funext i
  show fderiv ℝ (fun _ : (Fin 1 ⊕ Fin 1) → ℝ => (0 : ℝ)) c (Pi.single i 1) = 0
  rw [fderiv_const_apply]
  all_goals simp

/-- Known answer: the Jacobian of the identity map is the identity matrix. -/
example (x : (Fin 1 ⊕ Fin 1) → ℝ) : phaseJacobian (id : ((Fin 1 ⊕ Fin 1) → ℝ) → _) x = 1 := by
  rw [phaseJacobian, fderiv_id, ContinuousLinearMap.coe_id, LinearMap.toMatrix'_id]

/-- Witness: every point is a rest solution of the zero Hamiltonian. -/
theorem solvesCanonicalHamilton_const_test (c : (Fin 1 ⊕ Fin 1) → ℝ) :
    SolvesCanonicalHamilton (fun _ : (Fin 1 ⊕ Fin 1) → ℝ => (0 : ℝ)) (fun _ => c) := by
  intro t
  show HasDerivAt (fun _ : ℝ => c)
    (-(J (Fin 1) ℝ *ᵥ phaseGrad (fun _ : (Fin 1 ⊕ Fin 1) → ℝ => (0 : ℝ)) c)) t
  rw [phaseGrad_const_test, mulVec_zero, neg_zero]
  exact hasDerivAt_const (x := t) (c := c)

set_option maxHeartbeats 800000 in
/-- Witness for the linear theorem with the non-trivial symplectic matrix `J` (the exchange
`(q, p) ↦ (-p, q)`). -/
example (c : (Fin 1 ⊕ Fin 1) → ℝ) :
    SolvesCanonicalHamilton
      (fun w => (fun _ : (Fin 1 ⊕ Fin 1) → ℝ => (0 : ℝ)) ((J (Fin 1) ℝ)⁻¹ *ᵥ w))
      (fun t => J (Fin 1) ℝ *ᵥ (fun _ : ℝ => c) t) :=
  solvesCanonicalHamilton_linear_image (A := J (Fin 1) ℝ) (SymplecticGroup.J_mem (Fin 1) ℝ)
    (H := fun _ => 0) (z := fun _ => c)
    (solvesCanonicalHamilton_const_test c)

/-- Witness for the diffeomorphism theorem: the identity is a C¹ diffeomorphism with symplectic
Jacobian. -/
example (c : (Fin 1 ⊕ Fin 1) → ℝ) :
    SolvesCanonicalHamilton
      ((fun _ : (Fin 1 ⊕ Fin 1) → ℝ => (0 : ℝ)) ∘ (Equiv.refl ((Fin 1 ⊕ Fin 1) → ℝ)).symm)
      (Equiv.refl ((Fin 1 ⊕ Fin 1) → ℝ) ∘ fun _ : ℝ => c) := by
  refine solvesCanonicalHamilton_image_of_symplectic_diffeomorph _ contDiff_id contDiff_id ?_
    contDiff_const (solvesCanonicalHamilton_const_test c)
  intro x
  rw [Equiv.coe_refl, phaseJacobian, fderiv_id, ContinuousLinearMap.coe_id, LinearMap.toMatrix'_id]
  exact one_mem _

end Coelestis.ClassicalMechanics
