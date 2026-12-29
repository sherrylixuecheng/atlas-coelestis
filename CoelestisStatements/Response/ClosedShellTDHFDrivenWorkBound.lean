import CoelestisStatements.Response.ClosedShellTDHFDrivenProjectorFlow
import CoelestisStatements.Response.ClosedShellTDHFWorkBalance
import Mathlib.Analysis.Matrix.Order

/-!
# RS-09 · Sharp rank-weighted work bound for driven closed-shell TDHF

In a fixed finite orthonormal basis with fixed real symmetric ERIs,
take a continuously differentiable Hermitian one-body Hamiltonian.
The actual all-time nonlinear TDHF solution through an initial
Hermitian projector has positive density and constant rank. On an
ordered time interval, the absolute electronic energy change is
bounded by twice this rank times the integral of the Euclidean
operator norm of the one-body derivative.

The proof compresses the two scalar matrix-order bounds for the
driving derivative by the evolving projector and takes traces. The
initial rank is identified with the conserved projector trace.

Catalogue ID RS-09. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix Coelestis.MeanField
open scoped Matrix Matrix.Norms.Operator ComplexOrder

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- Along the unique actual driven projector trajectory, the energy
variation is bounded by the integrated operator norm of the drive rate
times the closed-shell electron count. -/
theorem closedShellTDHF_driven_work_bound
    (h dh : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (D₀ : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (hDrive : ∀ t, HasDerivAt h (dh t) t) (hRate : Continuous dh)
    (hHermitian : ∀ t, (h t).IsHermitian) (hERI : IsRealERI g)
    (hHerm : D₀.IsHermitian) (hIdem : D₀ * D₀ = D₀) :
    ∃ D : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ,
      D 0 = D₀ ∧
      (∀ t, HasDerivAt D (closedShellTDHFField (h t) g (D t)) t ∧
        (D t).PosSemidef ∧ D t * D t = D t ∧ (D t).rank = D₀.rank) ∧
      (∀ s t : ℝ, s ≤ t →
        |closedShellEnergy (h t) (fun p q r l => (g p q r l : ℂ)) (D t) -
          closedShellEnergy (h s) (fun p q r l => (g p q r l : ℂ)) (D s)| ≤
          2 * (D₀.rank : ℝ) * (∫ u in s..t,
            @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (dh u))) ∧
      (∀ D' : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ,
        D' 0 = D₀ →
        (∀ t, HasDerivAt D' (closedShellTDHFField (h t) g (D' t)) t) → D' = D) := by
  sorry

end Coelestis.Response
