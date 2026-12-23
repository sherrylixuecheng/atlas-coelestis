import Coelestis.QuantumFieldTheory.ScalarBubbleHolomorphic

set_option autoImplicit false
open Set
namespace Coelestis.QuantumFieldTheory

example : (0 : ℂ) ∈ scalarBubbleSlit 1 := by
  left
  norm_num

example : scalarBubbleAnalytic 1 0 = 0 := by
  simp [scalarBubbleAnalytic, scalarBubbleComplexDenominator]

example : DifferentiableOn ℂ (scalarBubbleAnalytic 1) (scalarBubbleSlit 1) :=
  scalar_bubble_holomorphic 1 (by norm_num)

/-- At mass `m = 2` the threshold is `4m² = 16`: the real point `20` lies on the cut,
while `20 + i` is off the cut and the bubble is complex differentiable there. -/
example : (20 : ℂ) ∉ scalarBubbleSlit 2 ∧ (20 + Complex.I) ∈ scalarBubbleSlit 2 := by
  constructor
  · simp only [scalarBubbleSlit, Set.mem_setOf_eq, not_or]
    norm_num
  · right
    simp

example : DifferentiableWithinAt ℂ (scalarBubbleAnalytic 2) (scalarBubbleSlit 2)
    (20 + Complex.I) :=
  scalar_bubble_holomorphic 2 (by norm_num) _ (Or.inr (by simp))

end Coelestis.QuantumFieldTheory
