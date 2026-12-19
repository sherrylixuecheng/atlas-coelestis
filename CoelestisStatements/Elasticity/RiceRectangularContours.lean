import Mathlib

/-!
# Rice-current flux for nested rectangular contours (EA-23)

For a continuous planar current, assume the classical derivative exists in
the four open rectangles covering the rectangular frame between contours.
Assume its supplied divergence is zero on the frame. The rectangle divergence
theorem and cancellation of oriented interior edges give equal fluxes on
the two boundaries. For a Rice current these hypotheses isolate the contour
step from local elasticity. General curved contours and a discontinuous
crack-face current require a separate slit-domain treatment.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open Set MeasureTheory

/-- Outward normal flux around a rectangle, with positive orientation. -/
noncomputable def riceRectangleFlux (P Q : ℝ × ℝ → ℝ) (a b : ℝ × ℝ) : ℝ :=
  (((∫ x in a.1..b.1, Q (x, b.2)) - ∫ x in a.1..b.1, Q (x, a.2)) +
    ∫ y in a.2..b.2, P (b.1, y)) - ∫ y in a.2..b.2, P (a.1, y)

/-- An inner and an outer rectangular contour carry the same flux across a divergence-free frame. -/
theorem rice_nested_rectangle_flux (P Q : ℝ × ℝ → ℝ)
    (dP dQ : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ)
    (a b c d : ℝ × ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hP : Continuous P) (hQ : Continuous Q)
    (hDiff : ∀ x ∈ Icc a d, (x.1 ≤ b.1 ∨ c.1 ≤ x.1 ∨ x.2 ≤ b.2 ∨ c.2 ≤ x.2) →
      HasFDerivAt P (dP x) x ∧ HasFDerivAt Q (dQ x) x ∧
      dP x (1, 0) + dQ x (0, 1) = 0) :
    riceRectangleFlux P Q a d = riceRectangleFlux P Q b c := by
  sorry

end Coelestis.Elasticity
