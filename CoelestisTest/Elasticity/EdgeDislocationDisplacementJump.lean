import Coelestis.Elasticity.EdgeDislocationDisplacementJump

/-! # Traces at the negative unit point for a unit Burgers vector. -/
set_option autoImplicit false
namespace Coelestis.Elasticity

open Filter
open scoped Topology

example : Tendsto (edgeDisplacementX 1 (1 / 4) (-1)) (𝓝[>] 0) (𝓝 (1 / 2)) :=
  (edge_displacement_burgers_jump 1 (1 / 4) (-1) (by norm_num) (by norm_num)).1

example : edgeDisplacementY 0 (1 / 4) (-1) 0 = 0 := by simp [edgeDisplacementY]

/-! ## Single-cut Volterra displacement (EA-20, EA-55) -/

open Filter
open scoped Topology

example : Tendsto (edgeDisplacementX_singleCut 1 (1 / 4) (-1)) (𝓝[>] 0) (𝓝 (1 / 2)) :=
  (edge_displacement_burgers_jump_singleCut 1 (1 / 4) (-1) (by norm_num) (by norm_num)).1

example : edgeDisplacementY 0 (1 / 4) (-1) 0 = 0 := by simp [edgeDisplacementY]

/-- Known answer: on the cut the angle takes its upper value π, so u_x(−1, 0) = b/2. -/
example (b : ℝ) : edgeDisplacementX_singleCut b (1 / 4) (-1) 0 = b / 2 := by
  have hθ : edgeAngle (-1) 0 = Real.pi := by
    unfold edgeAngle
    exact Complex.arg_eq_pi_iff.mpr ⟨by simp, by simp⟩
  rw [edgeDisplacementX_singleCut, hθ]
  field_simp [Real.pi_ne_zero]
  ring

/-- Known answer: on the positive x-axis the angle is 0, so u_x(1, 0) = 0
(the earlier chart gave b/2 here, with a spurious jump across this axis). -/
example (b : ℝ) : edgeDisplacementX_singleCut b (1 / 4) 1 0 = 0 := by
  have hθ : edgeAngle 1 0 = 0 := by
    unfold edgeAngle
    exact Complex.arg_eq_zero_iff.mpr ⟨by simp, by simp⟩
  rw [edgeDisplacementX_singleCut, hθ]
  simp

/-- Non-vacuity of the continuity theorem: no jump across the positive x-axis at (1, 0). -/
example : ContinuousAt (fun p : ℝ × ℝ => edgeDisplacementX_singleCut 1 (1 / 4) p.1 p.2) (1, 0) :=
  (edge_displacement_continuousAt_off_cut 1 (1 / 4) 1 0 (by norm_num) (Or.inl one_pos)).1

end Coelestis.Elasticity
