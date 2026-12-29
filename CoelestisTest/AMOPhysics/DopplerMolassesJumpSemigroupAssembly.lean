import Coelestis.AMOPhysics.DopplerMolassesJumpSemigroupAssembly
import Mathlib.Tactic

/-! # AM-14 · A positive two-unit transition for the actual recoil process -/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

private noncomputable def axialWeight : Fin 3 → ℝ := ![1 / 6, 2 / 3, 1 / 6]
private def axialEmission : Fin 3 → ℝ := ![-1, 0, 1]

/-- The six beams each scatter at rate one half from rest. The
resulting mass-one transition row has strictly positive probability
for a two-unit positive recoil at time one. -/
example :
    molassesScaledEscapeRate 2 1 1 (-1) 1 1 0 = 3 ∧
    ∃ P : ℝ → ℝ → ℝ → ℝ, HasSum (P 1 0) 1 ∧ 0 < P 1 0 2 := by
  have hWeight (j : Fin 3) : 0 ≤ axialWeight j := by
    fin_cases j <;> norm_num [axialWeight]
  have hSum : ∑ j, axialWeight j = 1 := by
    norm_num [axialWeight, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
  refine ⟨?_, ?_⟩
  · norm_num [molassesScaledEscapeRate, molassesExactBeamRate, beamScatteringRate,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
  · obtain ⟨P, _, _, hMass, _, _, hPositive⟩ :=
      molasses_exact_jump_semigroup 1 2 1 1 (-1) 1 1 axialWeight axialEmission
        one_pos (by norm_num) one_pos one_pos one_pos one_pos hWeight hSum
    have hTarget : molassesScaledRecoilTarget 1 1 1 0 (axialEmission 2) 0 = 2 := by
      norm_num [molassesScaledRecoilTarget, axialEmission, molassesBeamAxial]
    have hRecoil : 0 < P 1 0 (molassesScaledRecoilTarget 1 1 1 0 (axialEmission 2) 0) :=
      hPositive 1 one_pos 0 0 2 (by norm_num [axialWeight])
    exact ⟨P, hMass 1 zero_le_one 0, hTarget ▸ hRecoil⟩

end Coelestis.AMOPhysics
