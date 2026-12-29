import CoelestisStatements.Response.RPAStability

/-!
# RS-09 · Complex RPA spectrum with a semidefinite sum block

Positive definiteness of the real difference block gives the Casida
coordinate change. At each complex frequency this change induces a
linear equivalence from the RPA eigenspace to the Casida eigenspace at
the squared frequency. A positive semidefinite sum block then forces
the full complex spectrum to consist of the signed real square roots
of the nonnegative Casida eigenvalues, allowing zero.

The proof uses the existing real intertwining and the spectral
decomposition of the real semidefinite Casida matrix. The equivalence
is a statement about geometric multiplicities.
-/

set_option autoImplicit false

open Matrix Module.End
open scoped MatrixOrder

namespace Coelestis.Response

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The complexified RPA and Casida eigenspaces are linearly isomorphic
at the frequency and its square, including frequency zero. -/
theorem rpa_complex_casida_eigenspaces
    (A B : Matrix m m ℝ) (hS : (A - B).PosDef) (ω : ℂ) :
    Nonempty
      (eigenspace ((QM.ManyBody.rpaMatrix A B).map Complex.ofReal).mulVecLin ω ≃ₗ[ℂ]
        eigenspace ((QM.ManyBody.casidaMatrix A B).map Complex.ofReal).mulVecLin (ω ^ 2)) := by
  sorry

/-- Under semidefinite stability all complex RPA frequencies are signed
real roots of nonnegative Casida eigenvalues. -/
theorem rpa_semidefinite_spectrum_signed_roots
    (A B : Matrix m m ℝ) (hP : (A + B).PosSemidef) (hS : (A - B).PosDef) (ω : ℂ) :
    let R := (QM.ManyBody.rpaMatrix A B).map Complex.ofReal
    let C := QM.ManyBody.casidaMatrix A B
    (ω ∈ spectrum ℂ R ↔ ω ^ 2 ∈ spectrum ℂ (C.map Complex.ofReal)) ∧
    (ω ∈ spectrum ℂ R ↔
      ∃ μ ∈ spectrum ℝ C, 0 ≤ μ ∧ (ω = (Real.sqrt μ : ℂ) ∨ ω = -(Real.sqrt μ : ℂ))) := by
  sorry

end Coelestis.Response
