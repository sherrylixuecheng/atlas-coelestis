import Coelestis.Response.CoupledPerturbedHFBranch

/-! # RS-08 · The stationary branch in a two-orbital model

The reference energies are zero and one, and the two-electron integrals
vanish. The one-body perturbation has off-diagonal entry one. The exact
CPHF Hessian is the unit matrix and the stationary density branch has
virtual–occupied derivative −1. -/

set_option autoImplicit false

open Coelestis.Response Matrix
open scoped Matrix Topology

namespace CoelestisTest.Response

private abbrev Orbital := Unit ⊕ Unit

private def eps : Orbital → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
private def perturbation : Matrix Orbital Orbital ℝ := Matrix.fromBlocks 0 1 1 0
private def eri (_ _ _ _ : Orbital) : ℝ := 0

private theorem hSym : (Matrix.diagonal eps).IsSymm := diagonal_transpose eps

private theorem hPerturbation : perturbation.IsSymm := by
  ext p q
  rcases p with p | p <;> rcases q with q | q <;> simp [perturbation, Matrix.one_apply]

private theorem hCanon :
    rhfFock (Matrix.diagonal eps) perturbation eri 0 occProj = Matrix.diagonal eps := by
  ext p q
  simp [rhfFock, rhfTwoElectron, eri]

private theorem hHessian : cphfMatrix eps eri = 1 := by
  ext p q
  obtain ⟨a, i⟩ := p
  obtain ⟨b, j⟩ := q
  cases a
  cases i
  cases b
  cases j
  simp [cphfMatrix, eps, eri, Matrix.one_apply]

/-- The actual stationary branch exists and rotates the reference occupied
orbital with the expected first-order virtual component. -/
example : ∃ D : ℝ → Matrix Orbital Orbital ℝ, D 0 = occProj ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), IsRHFSolution (rhfFock (Matrix.diagonal eps) perturbation eri t (D t)) (D t) 1) ∧
    HasDerivAt (fun t => D t (Sum.inr ()) (Sum.inl ())) (-1) 0 := by
  obtain ⟨D, hD0, _, hBranch, hResponse⟩ :=
    exists_rhf_stationary_branch_of_nonsingular_cphf (Matrix.diagonal eps) perturbation eri eps
      hSym hPerturbation (fun _ _ _ _ => ⟨rfl, rfl⟩) hCanon
      (by rw [hHessian, Matrix.det_one]; exact one_ne_zero)
  refine ⟨D, hD0, by simpa using hBranch, ?_⟩
  simpa [hHessian, voBlock, ovDensity, perturbation] using hResponse (Sum.inr ()) (Sum.inl ())

end CoelestisTest.Response
