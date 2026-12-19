import Mathlib

/-!
# EA-23 · Path independence through a smooth contour homotopy

Represent two closed curves by the ends of a differentiable periodic
parametrized strip. Pull back the two-dimensional normal-flux form
P dY − Q dX. The chain and product rules show that its curl is the
physical current divergence times the Jacobian of the strip, with
the mixed strip derivatives cancelling. If the current is
divergence-free throughout the strip, integration on the parameter
rectangle shows equality of the two contour fluxes. A strip crossing
a traction-free crack requires separate crack-face terms.
-/

set_option autoImplicit false
namespace Coelestis.Elasticity

open MeasureTheory Set

/-- Parametrized outward normal-flux density for a planar current. -/
def riceNormalFluxDensity (P Q : ℝ × ℝ → ℝ) (x tangent : ℝ × ℝ) : ℝ :=
  P x * tangent.2 - Q x * tangent.1

/-- Divergence-free current flux is invariant along a smooth strip of closed contours. -/
theorem rice_smooth_contour_homotopy_flux
    (P Q : ℝ × ℝ → ℝ) (Γ Γt Γs : ℝ × ℝ → ℝ × ℝ)
    (dP dQ : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ)
    (dΓ dΓt dΓs : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (hP : ∀ x, HasFDerivAt P (dP x) x) (hQ : ∀ x, HasFDerivAt Q (dQ x) x)
    (hΓ : ∀ z, HasFDerivAt Γ (dΓ z) z)
    (hΓt : ∀ z, HasFDerivAt Γt (dΓt z) z)
    (hΓs : ∀ z, HasFDerivAt Γs (dΓs z) z)
    (ht : ∀ z, dΓ z (1, 0) = Γt z) (hs : ∀ z, dΓ z (0, 1) = Γs z)
    (hMixed : ∀ z, dΓs z (1, 0) = dΓt z (0, 1))
    (hDiv : ∀ z, dP (Γ z) (1, 0) + dQ (Γ z) (0, 1) = 0)
    (hPeriod : ∀ t : ℝ, Γ (t, 0) = Γ (t, 1) ∧ Γt (t, 0) = Γt (t, 1)) :
    (∫ s in (0 : ℝ)..1, riceNormalFluxDensity P Q (Γ (0, s)) (Γs (0, s))) =
      ∫ s in (0 : ℝ)..1, riceNormalFluxDensity P Q (Γ (1, s)) (Γs (1, s)) := by
  sorry

end Coelestis.Elasticity
