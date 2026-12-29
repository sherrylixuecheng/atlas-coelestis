import Coelestis.QuantumFieldTheory.EuclideanBubbleJointBoundary

set_option autoImplicit false

open Complex Filter
open scoped Topology

namespace CoelestisTest.QuantumFieldTheory

open Coelestis.QuantumFieldTheory

-- The unequal physical masses 1 and 2 give a double root at their threshold s = 9.
-- Both sides converge to the common real value even in the joint limit.
example :
    let R := euclideanBubblePhysicalBoundaryReal 1 2 9
    Tendsto (fun p : ℝ × ℝ ↦ euclideanBubblePVAnalytic 1 2 p.1 (⟨9, p.2⟩ : ℂ) -
      euclideanBubblePVAnalytic 1 2 p.1 0) (atTop ×ˢ 𝓝[>] 0) (𝓝 (R : ℂ)) ∧
    Tendsto (fun p : ℝ × ℝ ↦ euclideanBubblePVAnalytic 1 2 p.1 (⟨9, -p.2⟩ : ℂ) -
      euclideanBubblePVAnalytic 1 2 p.1 0) (atTop ×ˢ 𝓝[>] 0) (𝓝 (R : ℂ)) := by
  have hJ : euclideanBubblePhysicalJump 1 2 9 = 0 := by
    norm_num [euclideanBubblePhysicalJump, unequalBubbleDiscLimit]
  simpa only [hJ, zero_div, add_zero, sub_zero] using
    euclidean_bubble_pv_joint_edges 1 2 9 (by norm_num) (by norm_num)

-- At s = 10 with the same masses the Källén square root is 3.
example :
    Tendsto (fun p : ℝ × ℝ ↦ euclideanBubblePVAnalytic 1 2 p.1 (⟨10, p.2⟩ : ℂ) -
      euclideanBubblePVAnalytic 1 2 p.1 (⟨10, -p.2⟩ : ℂ)) (atTop ×ˢ 𝓝[>] 0)
      (𝓝 ((3 / 5 : ℂ) * (Real.pi : ℂ) ^ 3 * I)) := by
  have hKallen : unequalBubbleKallen 10 (1 ^ 2) (2 ^ 2) = 9 := by
    norm_num [unequalBubbleKallen]
  have hsqrt : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  have hJ : euclideanBubblePhysicalJump 1 2 10 = (3 / 5 : ℂ) * (Real.pi : ℂ) ^ 3 * I := by
    unfold euclideanBubblePhysicalJump unequalBubbleDiscLimit
    rw [if_neg (by norm_num), hKallen, hsqrt]
    push_cast
    ring
  rw [← hJ]
  exact euclidean_bubble_pv_joint_physical_jump 1 2 10 (by norm_num) (by norm_num)

end CoelestisTest.QuantumFieldTheory
