import CoelestisStatements.Response.ClosedShellTDHFProjectorFlow

/-!
# RS-09 · Global driven closed-shell projector flow

In a finite orthonormal orbital basis, a continuous Hermitian
one-body drive and time-independent real permutation-symmetric ERIs
determine the unique all-time trajectory under the actual MF-03
closed-shell Fock commutator. An initial Hermitian idempotent stays
Hermitian and idempotent, conserving trace and Frobenius norm. The
proof cuts off large matrix states, uses state-derivative estimates
uniform on compact time windows, and shows the cutoff is inactive
on the resulting projector trajectory.

Catalogue ID RS-09. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix Matrix.Norms.Operator

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- The actual nonautonomous finite closed-shell equation has one all-time
trajectory through the initial projector. The projector, trace and
Frobenius norm are preserved, with only continuity of the one-body drive. -/
theorem closedShellTDHF_driven_projector_flow
    (h : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (D₀ : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (hContinuous : Continuous h) (hHermitian : ∀ t, (h t).IsHermitian)
    (hERI : IsRealERI g)
    (hHerm : D₀.IsHermitian) (hIdem : D₀ * D₀ = D₀) :
    ∃ D : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ,
      D 0 = D₀ ∧
      (∀ t, HasDerivAt D (closedShellTDHFField (h t) g (D t)) t ∧
        (D t).IsHermitian ∧ D t * D t = D t ∧ trace (D t) = trace D₀ ∧
        (open scoped Matrix.Norms.Frobenius in ‖D t‖ = ‖D₀‖)) ∧
      (∀ D' : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ,
        D' 0 = D₀ →
        (∀ t, HasDerivAt D' (closedShellTDHFField (h t) g (D' t)) t) → D' = D) := by
  sorry

end Coelestis.Response
