import CoelestisStatements.QuantumFieldTheory.ScalarPolynomialFock

/-!
# QF-01 · Fock inner product and symmetry of the algebraic scalar field

Version: the algebraic (finite-particle) symmetric Fock space over a complex one-particle
inner-product space `E` with an orthonormal algebraic basis `b`, realized as polynomials in the
basis modes as in `ScalarPolynomialFock`. The Fock (Bargmann–Segal) inner product makes the
monomials orthogonal with `⟨X^α, X^α⟩ = α! = ∏ᵢ αᵢ!`. It is Hermitian and positive definite.
For an orthonormal basis the annihilation operator `a(v)` (the derivation extending `⟨v, ·⟩`)
is the adjoint of the creation operator `a*(v)` (multiplication by the linear polynomial of
`v`), so the field `φ(v) = a(v) + a*(v)` is a symmetric operator on the finite-particle domain,
and the one-particle vectors `φ(v)Ω` have the one-particle inner product. Together with the
exact CCR of `ScalarPolynomialFock` this is the algebraic Fock representation of the CCR.

Not covered: the Hilbert completion and essential self-adjointness of `φ(v)`, a concrete
one-particle space `L²(mass shell)` with the positive-frequency map from test functions, and
the identification of `2 Im ⟨Kf, Kg⟩` with the Klein–Gordon causal pairing.
-/

set_option autoImplicit false
open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory

open MvPolynomial

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Fock weight `α! = ∏ᵢ αᵢ!` of an occupation multi-index. -/
def scalarFockWeight (α : ι →₀ ℕ) : ℕ :=
  α.prod fun _ k => k.factorial

/-- The Fock inner product `⟨P, Q⟩ = ∑_α conj(P_α) Q_α α!` on the polynomial model,
conjugate-linear in the first argument. -/
noncomputable def scalarFockInner (P Q : MvPolynomial ι ℂ) : ℂ :=
  ∑ α ∈ P.support, star (P.coeff α) * Q.coeff α * (scalarFockWeight α : ℂ)

/-- The Fock norm square is the weighted sum of squared coefficient moduli. -/
theorem scalar_fock_inner_self (P : MvPolynomial ι ℂ) :
    scalarFockInner P P =
      ((∑ α ∈ P.support, ‖P.coeff α‖ ^ 2 * (scalarFockWeight α : ℝ) : ℝ) : ℂ) := by
  sorry

/-- The Fock inner product is positive definite. -/
theorem scalar_fock_inner_self_pos (P : MvPolynomial ι ℂ) (hP : P ≠ 0) :
    0 < (scalarFockInner P P).re := by
  sorry

/-- The Fock inner product is Hermitian. -/
theorem scalar_fock_inner_conj_symm (P Q : MvPolynomial ι ℂ) :
    star (scalarFockInner P Q) = scalarFockInner Q P := by
  sorry

/-- For an orthonormal basis, annihilation is the Fock adjoint of creation. -/
theorem scalar_fock_annihilation_adjoint (b : Module.Basis ι ℂ E) (hOrtho : Orthonormal ℂ b)
    (v : E) (P Q : MvPolynomial ι ℂ) :
    scalarFockInner (scalarFockAnnihilation b v P) Q =
      scalarFockInner P (scalarFockLinearPolynomial b v * Q) := by
  sorry

/-- Creation is the Fock adjoint of annihilation. -/
theorem scalar_fock_creation_adjoint (b : Module.Basis ι ℂ E) (hOrtho : Orthonormal ℂ b)
    (v : E) (P Q : MvPolynomial ι ℂ) :
    scalarFockInner (scalarFockLinearPolynomial b v * P) Q =
      scalarFockInner P (scalarFockAnnihilation b v Q) := by
  sorry

/-- The algebraic field `φ(v) = a(v) + a*(v)` is symmetric for the Fock inner product. -/
theorem scalar_polynomial_field_symmetric (b : Module.Basis ι ℂ E) (hOrtho : Orthonormal ℂ b)
    (v : E) (P Q : MvPolynomial ι ℂ) :
    scalarFockInner (scalarPolynomialField b v P) Q =
      scalarFockInner P (scalarPolynomialField b v Q) := by
  sorry

/-- One-particle vectors `φ(v)Ω` carry the one-particle inner product. -/
theorem scalar_polynomial_field_vacuum_inner (b : Module.Basis ι ℂ E) (hOrtho : Orthonormal ℂ b)
    (v w : E) :
    scalarFockInner (scalarPolynomialField b v 1) (scalarPolynomialField b w 1) = ⟪v, w⟫_ℂ := by
  sorry

end Coelestis.QuantumFieldTheory
