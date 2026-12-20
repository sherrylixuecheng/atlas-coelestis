import CoelestisStatements.Astrophysics.BondiGlobalBranchAssembly

set_option autoImplicit false
namespace Coelestis.Astrophysics

example (p : BondiPhysicalParameters) (vPrime : ℝ → ℝ)
    (hWind : ∀ r : ℝ, 0 < r →
      r ^ 2 * (bondiPhysicalVelocity p r ^ 2 - p.c ^ 2) * vPrime r =
        bondiPhysicalVelocity p r * (2 * p.c ^ 2 * r - p.G * p.M))
    (hFarDensity : Tendsto (bondiPhysicalDensity p) atTop (𝓝 p.ρinf))
    (hFarVelocity : Tendsto (bondiPhysicalVelocity p) atTop (𝓝 0)) :
    ∃ S : BondiGlobalSolution p,
      S.ρ = bondiPhysicalDensity p ∧ S.v = bondiPhysicalVelocity p := by
  exact bondi_reconstructed_global_solution p vPrime hWind hFarDensity hFarVelocity

end Coelestis.Astrophysics
