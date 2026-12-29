import CoelestisStatements.Response.ClosedShellTDHFLinearization
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.ODE.ExistUnique

/-!
# RS-09 · Local nonlinear closed-shell TDHF projector flow

The autonomous finite electronic TDHF equation uses the closed-shell
Fock contraction with real permutationally symmetric two-electron
integrals and a Hermitian one-body matrix. A Hermitian idempotent initial
density determines a differentiable trajectory for sufficiently small
positive and negative times. The density remains Hermitian and
idempotent with the same trace. Any other differentiable solution of the
same equation near zero and with the same initial density agrees as a
germ at zero. Existence and uniqueness use the differentiable polynomial
commutator field. The adjoint solves the same equation, the idempotence
defect obeys a homogeneous commutator, and the trace derivative vanishes.

Catalogue ID RS-09. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix Set
open scoped Matrix Matrix.Norms.Operator Topology

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- The local autonomous TDHF flow preserves the Hermitian projector and
its electron-count convention. Uniqueness compares the germs through the
common initial time, including solutions defined on smaller intervals. -/
theorem closedShellTDHF_local_projector_flow
    (h : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (D₀ : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (hh : h.IsHermitian) (hg : IsRealERI g)
    (hHerm : D₀.IsHermitian) (hIdem : D₀ * D₀ = D₀) :
    ∃ (D : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ) (ε : ℝ),
      0 < ε ∧ D 0 = D₀ ∧
      (∀ t ∈ Ioo (-ε) ε,
        HasDerivAt D (closedShellTDHFField h g (D t)) t ∧
        (D t).IsHermitian ∧ D t * D t = D t ∧ trace (D t) = trace D₀) ∧
      (∀ D' : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ,
        D' 0 = D₀ →
        (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt D' (closedShellTDHFField h g (D' t)) t) →
        D' =ᶠ[𝓝 (0 : ℝ)] D) := by
  sorry

end Coelestis.Response
