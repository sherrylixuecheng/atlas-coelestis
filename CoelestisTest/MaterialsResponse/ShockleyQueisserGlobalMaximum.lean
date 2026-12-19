import Coelestis.MaterialsResponse.ShockleyQueisserGlobalMaximum

open Coelestis.MaterialsResponse

example (T : ℝ) (hT : 0 < T) : 0 < sqPhotonTail T 0 :=
  (sq_tail_properties hT).2.2 0 le_rfl

example (g : ℝ) : sqPower 2 1 1 1 g 0 = 0 := by simp [sqPower]

example : ∃ g v : ℝ, 0 ≤ g ∧ 0 < v ∧ 0 < sqPower 2 1 1 1 g v / 3 ∧
    ∀ b u : ℝ, 0 ≤ b → 0 ≤ u → sqPower 2 1 1 1 b u / 3 ≤ sqPower 2 1 1 1 g v / 3 :=
  sq_global_efficiency_maximum 2 1 1 1 3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
