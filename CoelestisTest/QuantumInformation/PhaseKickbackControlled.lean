import Coelestis.QuantumInformation.PhaseKickbackControlled

/-!
# Tests for the controlled phase-kickback stage (QI-141)

* Known answers: `controlledPow 2 U` is the identity on register value `0` and `U` on
  register value `1`; the uniform register amplitude `1/√2ᵗ` is Fourier column `0`.
* Non-vacuity: `U = -1` on a one-dimensional system with `t = 1`, `k = 1`: every vector is an
  eigenvector with eigenvalue `e^{iπ} = -1`.
-/

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation QuantumInfo
open scoped Matrix

/-- Known answer: on register value `1` the controlled stage applies `U` itself. -/
example (U : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) :
    controlledPow 2 U (a, 1) (b, 1) = U a b := by
  simp [controlledPow]

/-- Known answer: on register value `0` the controlled stage is the identity. -/
example (U : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) :
    controlledPow 2 U (a, 0) (b, 0) = (1 : Matrix (Fin 2) (Fin 2) ℂ) a b := by
  simp [controlledPow]

/-- Known answer: the controlled stage does not mix register values. -/
example (U : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) :
    controlledPow 2 U (a, 0) (b, 1) = 0 := by
  simp [controlledPow, Matrix.blockDiagonal_apply_ne]

/-- Known answer: the uniform register amplitude is Fourier column `0`. -/
example (t : ℕ) (j : Fin (2 ^ t)) :
    phaseColumn (2 ^ t) ⟨0, Nat.two_pow_pos t⟩ j = (Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℂ)⁻¹ := by
  rw [phaseColumn_apply]
  simp

/-- Non-vacuity witness: `U = -1` on `Fin 1`, `t = 1`, `k = 1` satisfies the eigen-equation, so
the controlled kickback applies. -/
example :
    controlledPow (2 ^ 1) (-1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ
        productState (fun _ : Fin 1 => (1 : ℂ))
          (fun _ : Fin (2 ^ 1) => (Real.sqrt ((2 ^ 1 : ℕ) : ℝ) : ℂ)⁻¹)
      = productState (fun _ : Fin 1 => (1 : ℂ))
          (fun j => phaseColumn (2 ^ 1) ⟨1, by norm_num⟩ j) := by
  refine controlledPow_kickback (by norm_num) ?_
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / (2 : ℂ) ^ 1) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / (2 : ℂ) ^ 1
        = Real.pi * Complex.I by push_cast; ring]
    exact Complex.exp_pi_mul_I
  rw [hexp]
  funext i
  fin_cases i
  simp [Matrix.mulVec, dotProduct]

end Coelestis.QuantumInformation.Test
