import Coelestis.Microstructure.MullinsSekerkaOneSided

/-! Non-vacuity and known-answer checks. -/
set_option autoImplicit false

namespace Coelestis.Microstructure

example : ∃ R : ℝ, 0 < R ∧ (∃ m : ℕ, 0 < m ∧ 0 < mullinsSekerkaModeGrowth m 1 1 R 1) := by
  refine ⟨15, by norm_num, ?_⟩
  apply (mullinsSekerka_shape_instability 1 1 15 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).mpr
  norm_num

example : mullinsSekerkaModeGrowth 1 1 1 14 1 = 0 := by
  rw [mullinsSekerkaModeGrowth_factor 1 1 1 14 1 (by norm_num)]
  norm_num [mullinsSekerkaModeFactor]

end Coelestis.Microstructure
