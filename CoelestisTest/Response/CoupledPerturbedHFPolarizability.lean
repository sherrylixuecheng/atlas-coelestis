import Coelestis.Response.CoupledPerturbedHFPolarizability

/-! # RS-08 · Actual second field derivative in a two-orbital RHF model

With reference energies zero and one, zero two-electron integrals and unit
off-diagonal field coupling, the minimizing branch has electronic field
curvature −4. -/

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
  rcases p with p | p <;> rcases q with q | q <;> simp [perturbation]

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
  simp [cphfMatrix, eps, eri]

/-- The actual branch energy has second field derivative −4 under unit mixing. -/
example : ∃ D : ℝ → Matrix Orbital Orbital ℝ, D 0 = occProj ∧
    HasDerivAt (deriv (fun t => rhfEnergy (Matrix.diagonal eps) perturbation eri t (D t))) (-4) 0 := by
  have hPositive : (cphfMatrix eps eri).PosDef := by
    rw [hHessian]
    exact Matrix.PosDef.one
  obtain ⟨D, hD0, _, _, hEnergy, _, _⟩ :=
    exists_rhf_locally_minimizing_branch_with_static_polarizability
      (Matrix.diagonal eps) perturbation eri eps hSym hPerturbation
      (fun _ _ _ _ => ⟨rfl, rfl⟩) hCanon hPositive
  refine ⟨D, hD0, ?_⟩
  norm_num [hHessian, dotProduct, voBlock, perturbation] at hEnergy
  exact hEnergy

end CoelestisTest.Response
