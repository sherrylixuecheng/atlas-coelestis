import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-!
# MF-18 · McWeeny purification

For a finite complex Hermitian density matrix in an orthonormal basis, the
unconstrained cubic iteration evolves each occupation in a fixed eigenbasis.
On either side of half occupation it converges to the corresponding zero or
one occupation, and half occupation is fixed. The spectral limit is an
orthogonal projector when the input has no half occupation. No trace or
electron-count constraint is imposed. The scalar proof uses a geometric
bound below one half and reflection about one half for the upper interval.
-/

set_option autoImplicit false

namespace Coelestis.MeanField

open Filter Matrix
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unconstrained cubic update for a finite density matrix. -/
def mcweenyStep (D : Matrix ι ι ℂ) : Matrix ι ι ℂ := 3 * D ^ 2 - 2 * D ^ 3

/-- The density matrix after `n` updates. -/
def mcweenyIter : ℕ → Matrix ι ι ℂ → Matrix ι ι ℂ
  | 0, D => D
  | n + 1, D => mcweenyStep (mcweenyIter n D)

/-- The spectral projector onto occupations strictly greater than one half. -/
noncomputable def mcweenyProjector {D : Matrix ι ι ℂ} (hHerm : D.IsHermitian) :
    Matrix ι ι ℂ :=
  Unitary.conjStarAlgAut ℂ _ hHerm.eigenvectorUnitary
    (diagonal fun i => if 1 / 2 < hHerm.eigenvalues i then (1 : ℂ) else 0)

/-- In the finite matrix norm topology, the iterates converge to the
orthogonal projector onto occupations above one half. -/
theorem mcweeny_tendsto_projector {D : Matrix ι ι ℂ} (hHerm : D.IsHermitian)
    (hUnit : ∀ i, hHerm.eigenvalues i ∈ Set.Icc (0 : ℝ) 1)
    (hGap : ∀ i, hHerm.eigenvalues i ≠ 1 / 2) :
    Tendsto (fun n => mcweenyIter n D) atTop (𝓝 (mcweenyProjector hHerm)) ∧
      (mcweenyProjector hHerm).IsHermitian ∧
      mcweenyProjector hHerm * mcweenyProjector hHerm = mcweenyProjector hHerm := by
  sorry

/-- A mode with occupation one half keeps that eigenvalue through every update. -/
theorem mcweeny_half_mode (D : Matrix ι ι ℂ) (v : ι → ℂ)
    (hHalf : D *ᵥ v = (1 / 2 : ℂ) • v) (n : ℕ) :
    mcweenyIter n D *ᵥ v = (1 / 2 : ℂ) • v := by
  sorry

end Coelestis.MeanField
