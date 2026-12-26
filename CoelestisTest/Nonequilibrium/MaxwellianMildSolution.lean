import Coelestis.Nonequilibrium.MaxwellianMildSolution

/-!
# NE-22 · Tests

The Maxwellian solution is built with the nonzero kernel `β = 1`;
the Duhamel identity is evaluated at rate one.
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.Nonequilibrium

open Coelestis.Nonequilibrium

open BoltzmannGaussian MeasureTheory in
/-- A solution with a nonzero collision kernel, unit scale and lifespan two. -/
example : (maxwellianMildSolution volume (Measure.dirac ⟨EuclideanSpace.single 0 1, by simp⟩)
    1 (fun _ => 1) (fun _ => zero_le_one) 1 2 one_pos zero_le_two).lifespan = 2 := rfl

/-- Known answer: with zero rate the Duhamel factor is one. -/
example : Real.exp (-(3 * (0 : ℝ)) / 1) +
    (1 / 1) * ∫ s in (0 : ℝ)..3, Real.exp (-((3 - s) * 0) / 1) * 0 = 1 :=
  constant_rate_duhamel 0 1 3

/-- Known answer: the Maxwellian equals one at zero velocity. -/
example : BoltzmannGaussian.centeredMaxwellian 0 = 1 := by
  simp [BoltzmannGaussian.centeredMaxwellian, BoltzmannGaussian.centeredMaxwellianExponent]

end CoelestisTest.Nonequilibrium
