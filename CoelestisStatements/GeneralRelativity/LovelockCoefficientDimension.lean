import Mathlib

/-!
# GR-15 · Dimension cutoff for normal-tensor coefficients

Once a normal-tensor derivative has the repeated-index vanishing
property in all slots, nonzero components use each coordinate at most
twice. The coefficient of degree k in the metric second derivatives
has 4k+2 slots, counting its two free indices. This gives the sharp
necessary dimension 2k+1 for such a coefficient. The full symmetry
derivation for general natural tensors remains a separate step.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

/-- More than twice as many slots as coordinates forces a triple repeat. -/
theorem lovelock_three_slots_of_dimension {m n : ℕ} (hDim : 2 * n < m)
    (a : Fin m → Fin n) :
    ∃ i j k : Fin m, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ a i = a j ∧ a i = a k := by
  sorry

/-- The degree-k coefficient vanishes when repeated slots force zero
and the dimension is below 2k+1. -/
theorem lovelock_normal_coefficient_dimension_cutoff {n k : ℕ}
    (hDim : n < 2 * k + 1) (C : (Fin (4 * k + 2) → Fin n) → ℝ)
    (hRepeat : ∀ a i j l, i ≠ j → i ≠ l → j ≠ l → a i = a j → a i = a l → C a = 0)
    (a : Fin (4 * k + 2) → Fin n) : C a = 0 := by
  sorry

end Coelestis.GeneralRelativity
