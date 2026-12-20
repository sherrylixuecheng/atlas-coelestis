import CoelestisStatements.Astrophysics.BondiPhysicalFields

/-!
# AC-16 · Conditional assembly of the reconstructed global branch

Human reference: H. Bondi, *On spherically symmetrical accretion*,
Monthly Notices of the Royal Astronomical Society **112** (1952), 195–204.
This statement keeps the wind-equation and far-field certificates explicit.
-/

set_option autoImplicit false
namespace Coelestis.Astrophysics

theorem bondi_reconstructed_global_solution
    (p : BondiPhysicalParameters) (vPrime : ℝ → ℝ)
    (hWind : ∀ r : ℝ, 0 < r →
      r ^ 2 * (bondiPhysicalVelocity p r ^ 2 - p.c ^ 2) * vPrime r =
        bondiPhysicalVelocity p r * (2 * p.c ^ 2 * r - p.G * p.M))
    (hFarDensity : Tendsto (bondiPhysicalDensity p) atTop (𝓝 p.ρinf))
    (hFarVelocity : Tendsto (bondiPhysicalVelocity p) atTop (𝓝 0)) :
    ∃ S : BondiGlobalSolution p,
      S.ρ = bondiPhysicalDensity p ∧ S.v = bondiPhysicalVelocity p := by
  sorry

end Coelestis.Astrophysics
