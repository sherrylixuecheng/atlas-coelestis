import Coelestis.Electrochemistry.IonPairMassAction

/-! Tests for EC-13: non-vacuity witnesses and known values.
Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.Electrochemistry

/-- `K c = 2`: half of the electrolyte is free, and no other fraction in `(0, 1)` fits. -/
example (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (h : 1 - α = 2 * 1 * α ^ 2) : α = 1 / 2 := by
  obtain ⟨β, -, hUnique⟩ := ionPair_freeFraction_unique (K := 2) (c := 1) two_pos one_pos
  rw [hUnique α ⟨h0, h1, h⟩, hUnique (1 / 2) ⟨by norm_num, by norm_num, by norm_num⟩]

/-- The substitution with `L = 2`, `a = 1`: both intervals are degenerate and both sides vanish. -/
example : ∫ r in (1 : ℝ)..2 / 2, r ^ 2 * Real.exp (2 / r) = 0 := by
  rw [bjerrum_integral_substitution two_pos one_pos]
  norm_num

end Coelestis.Electrochemistry
