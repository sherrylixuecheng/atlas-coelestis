import Coelestis.ManyBody.FermionicDiagonalCanonicalSectors

/-! MB-19 · The zero normal sector admits a nonzero anomalous unitary. -/
set_option autoImplicit false
open Matrix
open scoped Matrix
namespace Coelestis.ManyBody

example : ∃ (p : Fin 1 → ℝ) (V : Matrix (Fin 1) (Fin 1) ℂ),
    p 0 = 0 ∧ V ≠ 0 ∧ V * Vᴴ = 1 ∧
    Matrix.diagonal (fun i => (p i : ℂ)) * Vᵀ +
      V * Matrix.diagonal (fun i => (p i : ℂ)) = 0 := by
  refine ⟨fun _ => 0, 1, rfl, one_ne_zero, ?_, ?_⟩
  · simp
  · simp

example :
    ((Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) : ℝ) : ℂ) = (4 / 5 : ℂ) := by
  rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : 0 ≤ (4 / 5 : ℝ))]
  norm_num

end Coelestis.ManyBody
