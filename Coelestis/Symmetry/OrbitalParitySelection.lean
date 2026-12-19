import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith

/-!
# SY-19 · Opposite orbital symmetries cannot couple along a symmetric path

For a path of real orbital Hamiltonians preserving a common symmetry
represented by a symmetric matrix, even and odd orbitals have a zero
Hamiltonian matrix element. This supplies the symmetry conservation
step separately from any particular orbital-level ordering.
-/
namespace Coelestis.Symmetry

open Matrix

/-- Symmetry-preserving Hamiltonians have no coupling between two orbitals
of opposite eigenvalue under the same symmetric symmetry operator. -/
theorem orbital_parity_decoupling {ι τ : Type*} [Fintype ι] (S : Matrix ι ι ℝ)
    (H : τ → Matrix ι ι ℝ) {u v : ι → ℝ} (hS : Sᵀ = S)
    (hu : S *ᵥ u = u) (hv : S *ᵥ v = -v) (hInv : ∀ t, Commute S (H t)) :
    ∀ t, u ⬝ᵥ (H t *ᵥ v) = 0 := by
  intro t
  have hA : u ⬝ᵥ (H t *ᵥ v) = -(u ⬝ᵥ (H t *ᵥ v)) := by
    calc
      u ⬝ᵥ (H t *ᵥ v) = (S *ᵥ u) ⬝ᵥ (H t *ᵥ v) := by rw [hu]
      _ = u ⬝ᵥ (S *ᵥ (H t *ᵥ v)) := by
        rw [dotProduct_comm (S *ᵥ u), ← hS, dotProduct_transpose_mulVec, hS]
      _ = u ⬝ᵥ (H t *ᵥ (S *ᵥ v)) := by
        rw [mulVec_mulVec, mulVec_mulVec, (hInv t).eq]
      _ = _ := by rw [hv, mulVec_neg, dotProduct_neg]
  linarith

end Coelestis.Symmetry
