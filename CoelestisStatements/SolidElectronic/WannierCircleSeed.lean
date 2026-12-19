import Mathlib

/-!
# BS-10 · Continuous unit Bloch seed on a one-dimensional Brillouin zone

A continuous family of projections onto complex lines over a circle
has a continuous unit section. On a finite subdivision of one period,
project a fixed reference vector on each segment. Match the resulting
nonzero sections by constant scalars at the joints, then correct the
endpoint mismatch with a continuous complex exponential before
descending to the circle. This constructs the seed from the line
projector. Obtaining an analytic projector from a spectral gap is separate.
-/

set_option autoImplicit false
open Set

namespace Coelestis.SolidElectronic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem wannier_circle_projector_unit_section (p : ℝ) (hp : 0 < p)
    (P : AddCircle p → E →L[ℂ] E) (hP : Continuous P)
    (hproj : ∀ t v, P t (P t v) = P t v)
    (hNonzero : ∀ t, ∃ v, P t v ≠ 0)
    (hLine : ∀ t v w, P t v = v → P t w = w → v ≠ 0 → ∃ a : ℂ, w = a • v) :
    ∃ u : C(AddCircle p, E), ∀ t, P t (u t) = u t ∧ ‖u t‖ = 1 := by
  sorry

end Coelestis.SolidElectronic
