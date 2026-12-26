import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic

/-!
# Isotropy about two centres gives homogeneity (AC-09)

The Robertson–Walker statements in the catalogue assume the full Killing algebra. For a scalar
field on a flat spatial slice, homogeneity need not be assumed: a function that depends only on
the distance to `p` and only on the distance to `q ≠ p` is constant, once the space contains a
direction orthogonal to `q - p` (dimension at least two). No continuity is used.
Neither input can be dropped: isotropy about one centre allows any function of the distance, and
in dimension one `cos (π x)` is symmetric about `0` and `1`.

Setting: a real inner product space; isotropy about a point is invariance on its spheres.
Proof sketch: spheres about `p` of radii `ρ` and `ρ'` with `|ρ - ρ'| ≤ 2 ‖q - p‖` contain points at
the same distance from `q`; radii are then joined in finitely many steps.
Not covered: metrics (as opposed to scalars), curved slices, and the spacetime theorem.
Catalogue id: AC-09. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Coelestis.Astrophysics

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A function radial about two distinct points is constant if some unit vector is orthogonal
to the line through them. -/
theorem constant_of_radial_about_two_points {f : E → X} {p q w : E} (hCentres : p ≠ q)
    (hUnit : ‖w‖ = 1) (hOrth : ⟪q - p, w⟫_ℝ = 0)
    (hFirst : ∀ x y, ‖x - p‖ = ‖y - p‖ → f x = f y)
    (hSecond : ∀ x y, ‖x - q‖ = ‖y - q‖ → f x = f y) (x y : E) : f x = f y := by
  sorry

/-- On a line the conclusion fails: `cos (π x)` is symmetric about `0` and about `1`. -/
theorem two_centres_insufficient_on_line :
    ∃ f : ℝ → ℝ, (∀ x y, ‖x - 0‖ = ‖y - 0‖ → f x = f y) ∧
      (∀ x y, ‖x - 1‖ = ‖y - 1‖ → f x = f y) ∧ f 0 ≠ f 1 := by
  sorry

end Coelestis.Astrophysics
