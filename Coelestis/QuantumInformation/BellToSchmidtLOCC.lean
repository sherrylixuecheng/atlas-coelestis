import Mathlib.Basic.Real.Star
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# QI-104 · Deterministic Bell-to-Schmidt conversion by one-way LOCC

A Bell coefficient matrix is proportional to the 2×2 identity. Alice's
two diagonal Kraus operators use the square roots of q and 1−q in opposite
orders and satisfy completeness. The first branch is already the target
Schmidt vector after normalization. In the second branch a communicated bit
tells both parties to flip their basis; the two coefficient matrices then
agree. This realizes bipartite pure-state conversion from a Bell pair to any
nonnegative two-term Schmidt vector, including endpoint parameters.
-/

namespace Coelestis.QuantumInformation

open Matrix
open scoped Matrix

/-- Kraus completeness and equality of corrected Bell-to-Schmidt branch coefficients. -/
theorem bell_to_schmidt_two_outcomes {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    let a := Real.sqrt q
    let b := Real.sqrt (1 - q)
    let K₀ : Matrix (Fin 2) (Fin 2) ℝ := !![a, 0; 0, b]
    let K₁ : Matrix (Fin 2) (Fin 2) ℝ := !![b, 0; 0, a]
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let Ψ : Matrix (Fin 2) (Fin 2) ℝ := (Real.sqrt 2)⁻¹ • 1
    K₀ᴴ * K₀ + K₁ᴴ * K₁ = 1 ∧ X * (K₁ * Ψ) * Xᵀ = K₀ * Ψ ∧
      a ^ 2 + b ^ 2 = 1 := by
  dsimp only
  have hs₀ := Real.sq_sqrt hq
  have hs₁ := Real.sq_sqrt (sub_nonneg.mpr hq')
  refine ⟨?_, ?_, by linarith⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply] <;>
      nlinarith
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring

end Coelestis.QuantumInformation
