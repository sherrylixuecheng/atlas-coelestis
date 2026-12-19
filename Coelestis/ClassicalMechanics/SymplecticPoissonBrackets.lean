import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Linear preservation of canonical Poisson brackets (CM-43)

A covector transforms by the transpose of the linear coordinate map.
The Poisson pairing of any two transformed covectors is unchanged precisely
when the phase-space matrix is symplectic. The converse evaluates the pairings
on each pair of standard basis covectors to recover the matrix equality.
Mathlib's `J` is `[0,-I; I,0]`, the negative of the common `(q,p)` Poisson
matrix. Either sign gives the same preservation criterion.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Matrix

/-- A linear map preserves all canonical gradient pairings, in Mathlib's `J` convention,
iff it is symplectic. -/
theorem symplectic_iff_preserves_poisson_pairing {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    A ∈ symplecticGroup n ℝ ↔ ∀ u v : (n ⊕ n) → ℝ,
      (Aᵀ *ᵥ u) ⬝ᵥ ((J n ℝ) *ᵥ (Aᵀ *ᵥ v)) = u ⬝ᵥ ((J n ℝ) *ᵥ v) := by
  have hPull (u v : (n ⊕ n) → ℝ) :
      (Aᵀ *ᵥ u) ⬝ᵥ ((J n ℝ) *ᵥ (Aᵀ *ᵥ v)) =
        u ⬝ᵥ ((A * J n ℝ * Aᵀ) *ᵥ v) := by
    have hTranspose : Aᵀ *ᵥ u = u ᵥ* A := by
      simpa using (vecMul_transpose Aᵀ u).symm
    rw [hTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  rw [SymplecticGroup.mem_iff]
  constructor
  · intro h u v
    rw [hPull, h]
  · intro h
    ext i j
    have hEntry := h (Pi.single i 1) (Pi.single j 1)
    rw [hPull] at hEntry
    simpa only [mulVec_single_one, single_dotProduct, one_mul, Matrix.col, Matrix.transpose_apply] using hEntry

end Coelestis.ClassicalMechanics
