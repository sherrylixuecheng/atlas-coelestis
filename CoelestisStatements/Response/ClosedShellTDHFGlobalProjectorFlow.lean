import CoelestisStatements.Response.ClosedShellTDHFProjectorFlow

/-!
# RS-09 · Global autonomous closed-shell TDHF projector flow

In a finite orthonormal orbital basis, the closed-shell Fock commutator
with a Hermitian one-body Hamiltonian and real permutation-symmetric
two-electron integrals evolves a Hermitian idempotent density on the
whole real time axis. The solution is unique, and its Hermiticity,
projector identity, trace and Frobenius norm are preserved. A smooth
bounded truncation supplies the global evolution, and local invariant
restarts show that the latter always solves the original equation.

Catalogue ID RS-09. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix Matrix.Norms.Operator

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- All-real-time unique evolution under the actual autonomous closed-shell
TDHF commutator, with the occupied projector and its norm preserved. -/
theorem closedShellTDHF_global_projector_flow
    (h : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (D₀ : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (hh : h.IsHermitian) (hg : IsRealERI g)
    (hHerm : D₀.IsHermitian) (hIdem : D₀ * D₀ = D₀) :
    ∃ D : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ,
      D 0 = D₀ ∧
      (∀ t, HasDerivAt D (closedShellTDHFField h g (D t)) t ∧
        (D t).IsHermitian ∧ D t * D t = D t ∧ trace (D t) = trace D₀ ∧
        (open scoped Matrix.Norms.Frobenius in ‖D t‖ = ‖D₀‖)) ∧
      (∀ D' : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ,
        D' 0 = D₀ →
        (∀ t, HasDerivAt D' (closedShellTDHFField h g (D' t)) t) → D' = D) := by
  sorry

end Coelestis.Response
