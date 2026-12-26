import Coelestis.AdvancedQuantum.LudersRepeatability

/-! Tests for QA-09. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

open Matrix
open scoped Matrix ComplexOrder

/-- A rank-two projection on a three-level system satisfies the hypotheses and is repeatable. -/
example (ρ : Matrix (Fin 3) (Fin 3) ℂ) (hρ : ρ.PosSemidef) :
    let P : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, 1, 0]
    trace (P * P * (P * ρ * P)) = trace (P * P * ρ) := by
  intro P
  have hP : P * P = P := by
    simp only [P, diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;> simp
  have hHerm : Pᴴ = P := by
    simp only [P, diagonal_conjTranspose]
    congr 1
    ext i
    fin_cases i <;> simp
  have hEffect : (1 - P * P).PosSemidef := by
    have h : 1 - P * P = (1 - P) * (1 - P)ᴴ := by
      rw [conjTranspose_sub, conjTranspose_one, hHerm, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, hP]
      simp
    rw [h]
    exact posSemidef_self_mul_conjTranspose _
  exact (luders_repeat_certain_iff P hHerm hEffect).2 (by rw [hP, hP]) ρ hρ

/-- The unsharp effect `1/4` on one level: first weight `1/4`, repeated weight `1/16`. -/
example : let M : Matrix (Fin 1) (Fin 1) ℂ := !![1 / 2]
    trace (M * M * 1) = 1 / 4 ∧ trace (M * M * (M * 1 * M)) = 1 / 16 := by
  intro M
  constructor <;> simp [M, Matrix.trace_fin_one, Matrix.mul_apply] <;> norm_num

end Coelestis.AdvancedQuantum
