import CoelestisStatements.Response.CoupledPerturbedHFBranch

/-!
# RS-08 · Strict local stability of the perturbed RHF branch

In a finite real canonical orbital basis with a fixed orthonormal metric,
a positive-definite real CPHF Hessian gives a locally minimizing branch for
the closed-shell RHF energy and its exact occupied–virtual response. For each
sufficiently small field the energy is strictly higher at every distinct
sufficiently nearby real orthogonal projector of the prescribed trace.

The proof uses the exact quadratic energy difference between projectors at
a stationary density. A normalized sequence of competing density differences
would limit to a nonzero tangent of the reference projector, on which the
quadratic form is twice the CPHF form. The comparison is local and restricted
to real closed-shell densities in the fixed basis.
-/

set_option autoImplicit false

open Filter Matrix
open scoped Matrix Topology ContDiff

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- Positive real orbital curvature yields a strict local minimum along the
stationary RHF branch, with the same exact linear density response. -/
theorem exists_rhf_locally_minimizing_branch_of_posDef_cphf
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
      ∀ p q, HasDerivAt (fun t => D t p q)
        (ovDensity (-((cphfMatrix ε eri)⁻¹ *ᵥ voBlock V)) p q) 0 := by
  sorry

end Coelestis.Response
