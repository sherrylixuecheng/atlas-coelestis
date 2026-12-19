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
  sorry

end Coelestis.ClassicalMechanics
