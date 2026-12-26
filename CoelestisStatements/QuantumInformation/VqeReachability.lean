import Mathlib.Analysis.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Tactic

/-!
# QI-77 · Reachability is exactly what makes a variational minimum the ground energy

Finite Hermitian matrices with a real `E₀` such that `H - E₀` is positive semidefinite. An ansatz
family of vectors attains the value `E₀ ‖ψ‖²` at a parameter exactly when the vector there
satisfies `H ψ = E₀ ψ`. A one-point family that stays at the excited state of `diag(0, 1)` keeps
the value one, so equality with the ground energy fails without reachability. For the
non-Hermitian matrix `!![0, 1; -1, 0]` the objective vanishes on every vector although the matrix
is injective, so the Hermitian hypothesis is needed for the converse.

Not covered: convergence of the optimization, noise, the bridge to `groundEnergy` in fqchem.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open Matrix

open scoped ComplexOrder

variable {ι Θ : Type*} [Fintype ι] [DecidableEq ι]

/-- The ansatz objective attains the spectral lower bound exactly at ground eigenvectors. -/
theorem vqe_attains_iff_ground_eigenvector {H : Matrix ι ι ℂ} {E₀ : ℝ}
    (hBound : (H - (E₀ : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef) (ψ : Θ → ι → ℂ) :
    (∃ θ, star (ψ θ) ⬝ᵥ (H *ᵥ ψ θ) = (E₀ : ℂ) * (star (ψ θ) ⬝ᵥ ψ θ)) ↔
      ∃ θ, H *ᵥ ψ θ = (E₀ : ℂ) • ψ θ := by
  sorry

/-- The two-level Hamiltonian `diag(0, 1)` is positive semidefinite with ground value zero, but
the excited state has objective one. -/
theorem vqe_unreachable_excited_state :
    (diagonal ![(0 : ℂ), 1]).PosSemidef ∧
      diagonal ![(0 : ℂ), 1] *ᵥ ![1, 0] = 0 ∧
      star ![(0 : ℂ), 1] ⬝ᵥ (diagonal ![(0 : ℂ), 1] *ᵥ ![0, 1]) = 1 := by
  sorry

/-- Without a Hermitian hypothesis the real objective can vanish identically although no nonzero
vector is annihilated. -/
theorem nonhermitian_objective_flat (x : Fin 2 → ℂ) :
    (star x ⬝ᵥ (!![(0 : ℂ), 1; -1, 0] *ᵥ x)).re = 0 ∧
      (!![(0 : ℂ), 1; -1, 0] *ᵥ x = 0 → x = 0) := by
  sorry

end Coelestis.QuantumInformation
