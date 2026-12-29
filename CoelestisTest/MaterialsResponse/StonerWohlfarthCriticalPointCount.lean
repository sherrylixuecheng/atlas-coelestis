import Coelestis.MaterialsResponse.StonerWohlfarthCriticalPointCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MR-16 · Above-astroid and balanced-fold known answers

The balanced field (1,1) gives two critical angles in one period. At the
balanced switching field, each component equals `(√2 / 2)³` and exactly
three critical angles remain. The second-quadrant fold is at `3π/4` and
is neither a local minimum nor a local maximum.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

open Real Set Stoodfast.Materials.Magnetism

noncomputable section

example : {θ : ℝ | θ ∈ Ico 0 (2 * π) ∧ swTorque 1 1 θ = 0}.ncard = 2 := by
  have h := sw_critical_point_count 1 1 one_pos one_pos
  norm_num [swAstroidScore] at h
  exact h

private def foldField : ℝ := (√(2 : ℝ) / 2) ^ 3

private lemma foldField_pos : 0 < foldField := by unfold foldField; positivity

private lemma fold_score : swAstroidScore foldField foldField = 1 := by
  let s : ℝ := √(2 : ℝ) / 2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hCube : (foldField ^ (1 / 3 : ℝ)) ^ 3 = s ^ 3 := cube_rpow_third foldField_pos.le
  have hRoot : foldField ^ (1 / 3 : ℝ) = s :=
    (pow_left_inj₀ (rpow_nonneg foldField_pos.le _) hs (by decide : 3 ≠ 0)).mp hCube
  rw [swAstroidScore, rpow_two_thirds foldField_pos.le, hRoot]
  have hSq : (√(2 : ℝ)) ^ 2 = 2 := sq_sqrt (by norm_num)
  dsimp [s]
  nlinarith

example : {θ : ℝ | θ ∈ Ico 0 (2 * π) ∧ swTorque foldField foldField θ = 0}.ncard = 3 := by
  simpa [fold_score] using sw_critical_point_count foldField foldField foldField_pos foldField_pos

example : swTorque foldField foldField (π - π / 4) = 0 ∧
    swStiffness foldField foldField (π - π / 4) = 0 ∧
    ¬ IsLocalMin (swEnergy foldField foldField) (π - π / 4) ∧
    ¬ IsLocalMax (swEnergy foldField foldField) (π - π / 4) := by
  have hAngle : π - π / 4 ∈ Ioo (π / 2) π := by constructor <;> linarith [pi_pos]
  have hActual := (sw_degenerate_iff foldField foldField (π - π / 4)).mpr (by
    rw [cos_pi_sub, sin_pi_sub, cos_pi_div_four, sin_pi_div_four]
    simp [foldField]
    ring)
  obtain ⟨θ, _, _, _, hUnique, hNotMin, hNotMax⟩ :=
    sw_oblique_astroid_fold foldField foldField foldField_pos foldField_pos fold_score
  have heq := hUnique (π - π / 4) hAngle hActual.1
  exact ⟨hActual.1, hActual.2, heq.symm ▸ hNotMin, heq.symm ▸ hNotMax⟩

end
end Coelestis.MaterialsResponse
