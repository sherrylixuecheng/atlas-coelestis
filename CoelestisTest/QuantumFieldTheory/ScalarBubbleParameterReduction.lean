import Coelestis.QuantumFieldTheory.ScalarBubbleParameterReduction

/-! # QF-32 · Equal denominators and the reference subtraction -/

open MeasureTheory Set
namespace Coelestis.QuantumFieldTheory

example :
    (∫ x : ℝ in 0..1, 1 / (x * 2 + (1 - x) * 2) ^ 2) = 1 / 4 := by
  rw [scalar_bubble_combine_propagators 2 2 (by norm_num) (by norm_num)]
  norm_num

example (m : ℝ) (hm : 0 < m) :
    (∫ x in Icc (0 : ℝ) 1, ∫ u in Ioi (0 : ℝ),
      (u / (u + scalarBubbleDenominator m 0 x) ^ 2 - u / (u + m ^ 2) ^ 2)) = 0 := by
  rw [scalar_bubble_spacelike_log m 0 hm le_rfl]
  simp [scalarBubbleDenominator]

end Coelestis.QuantumFieldTheory
