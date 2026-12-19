import Coelestis.QuantumFieldTheory.ScalarBubbleCut

/-! Known-answer checks for `ScalarBubbleCut`. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Complex

example (n : ℕ) : scalarBubbleLogJump 0 n = (Real.pi : ℂ) * I := by
  rw [scalar_bubble_logJump_phase]
  have hε : 0 < scalarBubbleRegulator n := by unfold scalarBubbleRegulator; positivity
  have hz : (⟨0, scalarBubbleRegulator n⟩ : ℂ) = (scalarBubbleRegulator n : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [hz, Complex.arg_ofReal_mul hε, Complex.arg_I]
  push_cast
  ring

end Coelestis.QuantumFieldTheory
