import CoelestisStatements.QuantumFieldTheory.ScalarBubbleInvariantDiscontinuity

/-!
# QF-32 · Scalar bubble threshold dichotomy

For positive unequal or equal internal masses, the scalar bubble splits at the
normal threshold `(m₁ + m₂)^2`.  Above it, Cutkosky's cutting rule (Cutkosky
1960, https://doi.org/10.1103/PhysRevLett.10.132) gives a nonzero purely
negative-imaginary discontinuity.  At and below it, both the boundary jump and
the discontinuity vanish.  Equality belongs to the latter branch.
-/

set_option autoImplicit false
open Complex Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

theorem scalar_bubble_unequal_mass_threshold_dichotomy
    (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    ((m₁ + m₂) ^ 2 < s ∧
      Tendsto (unequalBubbleJump m₁ m₂ s) (𝓝[>] 0)
        (𝓝 (-(4 : ℂ) * I * (unequalCutDensity m₁ m₂ (Real.sqrt s) : ℂ))) ∧
      (unequalBubbleDiscLimit m₁ m₂ s).re = 0 ∧
      (unequalBubbleDiscLimit m₁ m₂ s).im < 0 ∧
      unequalBubbleDiscLimit m₁ m₂ s ≠ 0) ∨
    (s ≤ (m₁ + m₂) ^ 2 ∧
      Tendsto (unequalBubbleJump m₁ m₂ s) (𝓝[>] 0) (𝓝 0) ∧
      unequalBubbleDiscLimit m₁ m₂ s = 0) := by
  rcases lt_or_ge ((m₁ + m₂) ^ 2) s with hs | hs
  · left
    exact ⟨hs, scalar_bubble_unequal_mass_cut_physical_signature m₁ m₂ s hm₁ hm₂ hs⟩
  · right
    exact ⟨hs, scalar_bubble_unequal_mass_cut_vanishes_at_or_below_threshold m₁ m₂ s hm₁ hm₂ hs⟩

end Coelestis.QuantumFieldTheory
