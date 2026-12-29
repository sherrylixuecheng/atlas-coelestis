import Coelestis.Astrophysics.IsotropyTwoCentres
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# AC-09 · Tests

The theorem is applied in the Euclidean plane; the one-dimensional failure is evaluated.
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.Astrophysics

open Coelestis.Astrophysics

/-- A function on the plane radial about the origin and about `(1, 0)` is constant. -/
example {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hFirst : ∀ x y, ‖x - 0‖ = ‖y - 0‖ → f x = f y)
    (hSecond : ∀ x y, ‖x - EuclideanSpace.single 0 1‖ = ‖y - EuclideanSpace.single 0 1‖ →
      f x = f y) : f 0 = f (EuclideanSpace.single 0 5) :=
  constant_of_radial_about_two_points (w := EuclideanSpace.single 1 1)
    (by
      intro h
      have h₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
      simp at h₀)
    (by simp) (by simp [EuclideanSpace.inner_single_left]) hFirst hSecond _ _

/-- Known answer: the one-dimensional example takes values `1` and `-1` at the two centres. -/
example : Real.cos (Real.pi * 0) = 1 ∧ Real.cos (Real.pi * 1) = -1 := by simp

end CoelestisTest.Astrophysics
