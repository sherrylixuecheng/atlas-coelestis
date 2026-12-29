import CoelestisStatements.Response.RamseyShieldingFiniteField
import CoelestisShared.SimpleEigenpairBranch
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor

/-! # RS-13 · Smooth finite ground energy and the Ramsey mixed Hessian

With a simple finite ground level and signed Hermitian matrix coefficients
of the two fields and their product, the exact electronic ground energy is
twice continuously differentiable at zero. The simple characteristic root
constructs the local implicit branch, which agrees with the actual lowest
eigenvalue. The accepted finite-field quotient then identifies the classical
mixed Hessian with the existing Ramsey coefficient. The magnetic operators
are supplied as matrices. -/

set_option autoImplicit false

open Matrix
open scoped ContDiff

namespace Coelestis.Response

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The ground energy of the actual finite two-field Hamiltonian is C² at
zero. No smooth eigenvalue branch is assumed. -/
theorem ramseyGroundEnergy_contDiffAt
    (e : ι → ℝ) (A B C : Matrix ι ι ℂ) (g : ι)
    (hGround : IsSimpleGround e g) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hC : C.IsHermitian) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => ramseyGroundEnergy e A B C p.1 p.2) 0 := by
  sorry

/-- The mixed second Fréchet derivative of the exact finite ground energy
equals the signed finite-dimensional Ramsey coefficient. -/
theorem ramseyGroundEnergy_mixedHessian
    (e : ι → ℝ) (A B C : Matrix ι ι ℂ) (g : ι)
    (hGround : IsSimpleGround e g) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hC : C.IsHermitian) :
    iteratedFDeriv ℝ 2 (fun p : ℝ × ℝ => ramseyGroundEnergy e A B C p.1 p.2) 0
      ![(1, 0), (0, 1)] = ramseyShielding e A B C g := by
  sorry

end Coelestis.Response
