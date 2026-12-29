import CoelestisStatements.MaterialsResponse.StonerWohlfarthAstroidCriticalPoints
import Mathlib.Data.Set.Card

/-!
# MR-16 · Global critical-point count for positive oblique fields

For positive reduced field components, the actual Stoner–Wohlfarth torque has
four, three or two zeros on one half-open period according as the field lies
inside, on or outside the astroid. The first and third quadrants each contain
one zero and the fourth has none. In the second quadrant the reciprocals of
sine and cosine give a scalar function with a unique minimum and two monotone
sides. Its minimum determines the count and identifies the on-astroid fold,
which is neither a local minimum nor a local maximum of the energy.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

open Set

noncomputable section

/-- The usual positive-oblique astroid criterion, equal to one at switching. -/
def swAstroidScore (hx hy : ℝ) : ℝ := hx ^ (2 / 3 : ℝ) + hy ^ (2 / 3 : ℝ)

/-- On one half-open rotation period the actual torque has 4, 3 or 2 critical
angles according as the positive oblique field is inside, on or outside the astroid. -/
theorem sw_critical_point_count (hx hy : ℝ) (hhx : 0 < hx) (hhy : 0 < hy) :
    {θ : ℝ | θ ∈ Ico 0 (2 * Real.pi) ∧ swTorque hx hy θ = 0}.ncard =
      if swAstroidScore hx hy < 1 then 4 else if swAstroidScore hx hy = 1 then 3 else 2 := by
  sorry

/-- At a positive oblique astroid field the second-quadrant critical point is
unique and degenerate, and is neither a local minimum nor a local maximum. -/
theorem sw_oblique_astroid_fold (hx hy : ℝ) (hhx : 0 < hx) (hhy : 0 < hy)
    (hScore : swAstroidScore hx hy = 1) :
    ∃ θ ∈ Ioo (Real.pi / 2) Real.pi,
      swTorque hx hy θ = 0 ∧ swStiffness hx hy θ = 0 ∧
      (∀ ζ ∈ Ioo (Real.pi / 2) Real.pi, swTorque hx hy ζ = 0 → ζ = θ) ∧
      ¬ IsLocalMin (swEnergy hx hy) θ ∧ ¬ IsLocalMax (swEnergy hx hy) θ := by
  sorry

end
end Coelestis.MaterialsResponse
