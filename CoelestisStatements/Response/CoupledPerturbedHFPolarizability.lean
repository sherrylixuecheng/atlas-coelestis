import CoelestisStatements.Response.CoupledPerturbedHFStability

/-!
# RS-08 / RS-04 · Static field curvature of a closed-shell RHF branch

For a finite real closed-shell RHF reference in a fixed orthonormal basis,
a positive-definite CPHF Hessian gives a locally minimizing perturbed density.
Its electronic energy has a second derivative at the reference along the
real affine field direction. The static polarizability in that direction
is the negative of the energy curvature and is strictly positive exactly
when the perturbing one-body matrix couples occupied and virtual orbitals.

The proof differentiates the stationary branch energy derivative using the
exact occupied–virtual density response. This concerns one real field
direction in the stated restricted class.
-/

set_option autoImplicit false

open Filter Matrix
open scoped Matrix Topology ContDiff

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- A positive CPHF Hessian gives the inverse-Hessian field curvature of the
locally minimizing RHF branch, with an exact zero-response criterion. -/
theorem exists_rhf_locally_minimizing_branch_with_static_polarizability
    (h V : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (ε : o ⊕ v → ℝ)
    (hh : h.IsSymm) (hV : V.IsSymm) (hERI : IsRealERI eri)
    (hCanon : rhfFock h V eri 0 occProj = diagonal ε)
    (hPos : (cphfMatrix ε eri).PosDef) :
    ∃ D : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℝ, D 0 = occProj ∧
      (∀ p q, ContDiffAt ℝ 1 (fun t => D t p q) 0) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        IsRHFSolution (rhfFock h V eri t (D t)) (D t) (Fintype.card o) ∧
        ∀ᶠ Q in 𝓝 (D t), Q.IsSymm → Q * Q = Q → Q.trace = (Fintype.card o : ℝ) →
          Q ≠ D t → rhfEnergy h V eri t (D t) < rhfEnergy h V eri t Q) ∧
      let b := voBlock V
      let α := 4 * (b ⬝ᵥ ((cphfMatrix ε eri)⁻¹ *ᵥ b))
      HasDerivAt (deriv (fun t => rhfEnergy h V eri t (D t))) (-α) 0 ∧
        0 ≤ α ∧ (α = 0 ↔ b = 0) := by
  sorry

end Coelestis.Response
