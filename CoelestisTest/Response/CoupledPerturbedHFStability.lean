import Coelestis.Response.CoupledPerturbedHFStability

/-! # RS-08 · A strictly locally minimizing two-orbital RHF branch

The real CPHF Hessian is the unit matrix. The off-diagonal perturbation
still gives virtual–occupied response −1 on the minimizing density branch. -/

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

/-- Unit orbital curvature gives a minimizing branch with nonzero response. -/
example : ∃ D : ℝ → Matrix Orbital Orbital ℝ, D 0 = occProj ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ Q in 𝓝 (D t),
      Q.IsSymm → Q * Q = Q → Q.trace = 1 → Q ≠ D t →
        rhfEnergy (Matrix.diagonal eps) perturbation eri t (D t) <
          rhfEnergy (Matrix.diagonal eps) perturbation eri t Q) ∧
    HasDerivAt (fun t => D t (Sum.inr ()) (Sum.inl ())) (-1) 0 := by
  have hPositive : (cphfMatrix eps eri).PosDef := by
    rw [hHessian]
    exact Matrix.PosDef.one
  obtain ⟨D, hD0, _, hBranch, hResponse⟩ :=
    exists_rhf_locally_minimizing_branch_of_posDef_cphf (Matrix.diagonal eps) perturbation eri eps
      hSym hPerturbation (fun _ _ _ _ => ⟨rfl, rfl⟩) hCanon hPositive
  refine ⟨D, hD0, hBranch.mono (fun t ht => ?_), ?_⟩
  · simpa using ht.2
  · simpa [hHessian, voBlock, ovDensity, perturbation] using
      hResponse (Sum.inr ()) (Sum.inl ())

end CoelestisTest.Response
