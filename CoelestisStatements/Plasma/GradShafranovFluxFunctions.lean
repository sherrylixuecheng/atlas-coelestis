import Mathlib

/-!
# Flux-function constancy along regular axisymmetric flux curves (PL-11)

At each point of a differentiable regular flux curve away from the symmetry
axis, the cylindrical magnetic and curl jets enter the three static
force-balance equations. Their toroidal component forces the gradient of
the toroidal flux to be parallel to the poloidal flux gradient. Dotting the
poloidal balance with the poloidal field gives the same condition for
pressure. Chain-rule derivatives along the given curve therefore vanish.
This does not construct flux curves or connect distinct components of a level set.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

/-- Pressure and toroidal flux are constant along a parametrized regular flux curve. -/
theorem gradShafranov_constant_on_regular_curve
    (F p R ψR ψZ FR FZ pR pZ velocityR velocityZ Jφ : ℝ → ℝ)
    (hR : ∀ t, 0 < R t) (hRegular : ∀ t, ψR t ≠ 0 ∨ ψZ t ≠ 0)
    (hTangent : ∀ t, ψR t * velocityR t + ψZ t * velocityZ t = 0)
    (hF : ∀ t, HasDerivAt F (FR t * velocityR t + FZ t * velocityZ t) t)
    (hp : ∀ t, HasDerivAt p (pR t * velocityR t + pZ t * velocityZ t) t)
    (μ : ℝ) (hμ : 0 < μ)
    (hBalance : ∀ t,
      let BR := -ψZ t / R t
      let BZ := ψR t / R t
      let Bφ := F t / R t
      let JR := -FZ t / (μ * R t)
      let JZ := FR t / (μ * R t)
      Jφ t * BZ - JZ * Bφ = pR t ∧
        JR * Bφ - Jφ t * BR = pZ t ∧ JZ * BR - JR * BZ = 0) :
    ∀ t : ℝ, F t = F 0 ∧ p t = p 0 := by
  sorry

end Coelestis.Plasma
