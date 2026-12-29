import CoelestisStatements.ClassicalMechanics.RestrictedThreeBody
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The three collinear equilibria of the circular restricted three-body problem (CM-27)

For a planar massless test body in the frame rotating with two circular primaries of
positive mass fractions `1 - μ` and `μ`, with unit total mass, separation and angular velocity,
there is exactly one equilibrium on each component of the axis minus the two primaries.
The zero set is computed from both partials of the existing rotating-frame potential.
The axis force increases strictly on each component, and a denominator-cleared polynomial
has opposite signs at finite brackets in the respective component closures. At each
of the three equilibria the existing linearization has a positive real eigenvalue.
The result concerns the collinear equilibria of the planar circular model.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

/-- The left, middle and right axis equilibria exist, exhaust the collision-free
collinear equilibria, and each has a strictly positive real linearized eigenvalue. -/
theorem crtbp_collinear_equilibria
    (μ : ℝ) (hMass₂ : 0 < μ) (hMass₁ : μ < 1) :
    ∃ left middle right : ℝ,
      left < -μ ∧ -μ < middle ∧ middle < 1 - μ ∧ 1 - μ < right ∧
      (∀ x : ℝ, (x ≠ -μ ∧ x ≠ 1 - μ ∧
          crtbpPotentialX μ x 0 = 0 ∧ crtbpPotentialY μ x 0 = 0) ↔
        x = left ∨ x = middle ∨ x = right) ∧
      (∀ x : ℝ, x = left ∨ x = middle ∨ x = right →
        ∃ ν : ℝ, 0 < ν ∧ (crtbpLinearization μ x 0).charpoly.IsRoot ν) := by
  sorry

end Coelestis.ClassicalMechanics
