import Coelestis.AdvancedQuantum.JostHighEnergy

set_option autoImplicit false

open Set Complex Filter Topology

namespace Coelestis.AdvancedQuantum

/-- Known answer: with no potential the Jost function is identically `-1` in this convention. -/
example (R : ℝ) (hR : 0 ≤ R) (k : ℂ) : jostFunction R (fun _ => 0) k = -1 := by
  rw [jostFunction_eq_neg_one_sub_integral R _ hR continuousOn_const k]
  simp

/-- Witness: for the well `V = -2` on `[0, 1]` (bound `B = 2`) at `k = 10`, the hypotheses hold
and `|F(10) + 1| ≤ 2/5`. -/
example : ‖jostFunction 1 (fun _ => -2) 10 + 1‖ ≤ 2 / 5 := by
  have h := jostFunction_add_one_norm_le 1 (fun _ => -2) zero_le_one continuousOn_const 2
    (fun _ _ => by norm_num) 10 (by simp) (by norm_num) (by norm_num)
  have h10 : ‖(10 : ℂ)‖ = 10 := by norm_num
  rw [h10] at h
  linarith

/-- The limit applies to the same well. -/
example : Tendsto (jostFunction 1 (fun _ => -2))
    (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}) (𝓝 (-1)) :=
  jostFunction_tendsto_neg_one 1 _ zero_le_one continuousOn_const

end Coelestis.AdvancedQuantum
