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

end Coelestis.QuantumFieldTheory
