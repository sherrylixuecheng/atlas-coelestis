import CoelestisStatements.Response.CoupledPerturbedHF
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# RS-08 · A local stationary closed-shell Hartree–Fock branch

In a finite real canonical orbital basis, an invertible coupled-perturbed
Hartree–Fock Hessian gives a local C¹ branch of stationary RHF densities.
The occupied–virtual graph chart gives orthogonal projectors of the
reference rank. Graph invariance under the actual self-consistent Fock
operator determines the implicit equation and its reference Jacobian.

The perturbation is a real symmetric one-body perturbation in a fixed
orthonormal basis. The conclusion is stationarity with the prescribed
density response. No positivity of the Hessian, minimizing property,
basis response or branch at a singular Hessian is asserted.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix Topology

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- An invertible CPHF Hessian at a canonical real RHF reference gives a
local stationary density branch with the exact CPHF response. -/
theorem exists_rhf_stationary_branch_of_nonsingular_cphf
    (h V : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (ε : o ⊕ v → ℝ)
    (hh : h.IsSymm) (hV : V.IsSymm) (hERI : IsRealERI eri)
    (hCanon : rhfFock h V eri 0 occProj = diagonal ε)
    (hDet : (cphfMatrix ε eri).det ≠ 0) :
    ∃ D : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℝ, D 0 = occProj ∧
      (∀ p q, ContDiffAt ℝ 1 (fun t => D t p q) 0) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), IsRHFSolution (rhfFock h V eri t (D t)) (D t) (Fintype.card o)) ∧
      ∀ p q, HasDerivAt (fun t => D t p q)
        (ovDensity (-((cphfMatrix ε eri)⁻¹ *ᵥ voBlock V)) p q) 0 := by
  sorry

end Coelestis.Response
