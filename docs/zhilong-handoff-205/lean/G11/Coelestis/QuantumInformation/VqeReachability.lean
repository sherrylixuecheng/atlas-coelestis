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
  have hShift (x : ι → ℂ) : (H - (E₀ : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ x =
      H *ᵥ x - (E₀ : ℂ) • x := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine exists_congr fun θ => ?_
  constructor
  · intro h
    have hZero : star (ψ θ) ⬝ᵥ ((H - (E₀ : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ ψ θ) = 0 := by
      rw [hShift, dotProduct_sub, dotProduct_smul, smul_eq_mul, h, sub_self]
    have hKernel := hBound.dotProduct_mulVec_zero_iff.mp hZero
    rwa [hShift, sub_eq_zero] at hKernel
  · intro h
    rw [h, dotProduct_smul, smul_eq_mul]

/-- The two-level Hamiltonian `diag(0, 1)` is positive semidefinite with ground value zero, but
the excited state has objective one. -/
theorem vqe_unreachable_excited_state :
    (diagonal ![(0 : ℂ), 1]).PosSemidef ∧
      diagonal ![(0 : ℂ), 1] *ᵥ ![1, 0] = 0 ∧
      star ![(0 : ℂ), 1] ⬝ᵥ (diagonal ![(0 : ℂ), 1] *ᵥ ![0, 1]) = 1 := by
  refine ⟨PosSemidef.diagonal ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal]
  · simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]

/-- Without a Hermitian hypothesis the real objective can vanish identically although no nonzero
vector is annihilated. -/
theorem nonhermitian_objective_flat (x : Fin 2 → ℂ) :
    (star x ⬝ᵥ (!![(0 : ℂ), 1; -1, 0] *ᵥ x)).re = 0 ∧
      (!![(0 : ℂ), 1; -1, 0] *ᵥ x = 0 → x = 0) := by
  constructor
  · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.mul_re]
    ring
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    ext i
    fin_cases i
    · exact h1
    · exact h0

end Coelestis.QuantumInformation
