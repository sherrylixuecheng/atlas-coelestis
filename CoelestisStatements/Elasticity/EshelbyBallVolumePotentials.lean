import CoelestisStatements.Elasticity.EshelbyEllipsoidBiPotentialQuartic

/-!
# EA-14 · Centered-ball volume potentials

A ball with positive radius is an equal-semiaxis ellipsoid. In the open
ball its Newtonian and radius volume potentials have degrees at most
two and four, respectively.
-/

set_option autoImplicit false

open LiebThirring MeasureTheory Metric MvPolynomial WithLp

namespace Coelestis.Elasticity

/-- Numerical equality of all semiaxes makes the closed ellipsoid the corresponding Euclidean ball. -/
theorem eshelby_equal_axis_ellipsoid_eq_closedBall (R : ℝ) (hR : 0 < R) :
    eshelbyEllipsoidRegion (fun _ => R) = closedBall (0 : Position) R := by
  sorry

/-- The actual centered-ball potentials are quadratic and quartic in its open interior. -/
theorem eshelby_centered_ball_volume_polynomials (R : ℝ) (hR : 0 < R) :
    ∃ P Q : MvPolynomial (Fin 3) ℝ, P.totalDegree ≤ 2 ∧ Q.totalDegree ≤ 4 ∧
      ∀ x : Position, x ∈ ball (0 : Position) R →
        (4 * Real.pi)⁻¹ * (∫ y in ball (0 : Position) R, ‖x - y‖⁻¹) = eval (ofLp x) P ∧
        -(8 * Real.pi)⁻¹ * (∫ y in ball (0 : Position) R, ‖x - y‖) = eval (ofLp x) Q := by
  sorry

end Coelestis.Elasticity
