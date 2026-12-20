import Coelestis.Astrophysics.BondiPhysicalFields

/-!
# AC-16 · Conditional assembly of the reconstructed global branch

The isothermal Mach root and the physical reconstruction are already available in
`BondiPhysicalFields`.  This file assembles them into the repository's
`BondiGlobalSolution` interface.  The two genuinely global analytic obligations
that are not proved by the reduced-root construction are kept explicit: a choice
of derivative satisfying the wind equation, and the two far-field limits.

Thus this is a conditional global branch theorem.  It does not claim to prove
regularity of the selected root on all of `(0, ∞)` or either limit at infinity.
-/

set_option autoImplicit false
namespace Coelestis.Astrophysics

/-/ Given the reconstructed fields, supplied global wind and far-field certificates
assemble a `BondiGlobalSolution` whose density and velocity are fixed by the unique
positive dimensionless isothermal branch. -/
theorem bondi_reconstructed_global_solution
    (p : BondiPhysicalParameters) (vPrime : ℝ → ℝ)
    (hWind : ∀ r : ℝ, 0 < r →
      r ^ 2 * (bondiPhysicalVelocity p r ^ 2 - p.c ^ 2) * vPrime r =
        bondiPhysicalVelocity p r * (2 * p.c ^ 2 * r - p.G * p.M))
    (hFarDensity : Tendsto (bondiPhysicalDensity p) atTop (𝓝 p.ρinf))
    (hFarVelocity : Tendsto (bondiPhysicalVelocity p) atTop (𝓝 0)) :
    ∃ S : BondiGlobalSolution p,
      S.ρ = bondiPhysicalDensity p ∧ S.v = bondiPhysicalVelocity p := by
  let S : BondiGlobalSolution p :=
    { ρ := bondiPhysicalDensity p
      v := bondiPhysicalVelocity p
      vPrime := vPrime
      positive := fun r hr => bondiPhysicalFields_positive p hr
      continuity := fun r hr => bondiPhysicalFields_continuity p hr
      windEquation := hWind
      bernoulli := fun r hr => bondiPhysicalFields_bernoulli p hr
      farFieldDensity := hFarDensity
      farFieldVelocity := hFarVelocity }
  exact ⟨S, rfl, rfl⟩

end Coelestis.Astrophysics
