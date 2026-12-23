import CoelestisStatements.Astrophysics.BondiPolytropic
import CoelestisStatements.Astrophysics.BondiPolytropicSonicSlope

/-!
# AC-39 · Local polytropic Bondi sonic relations

This file is the scope-closed AC-39 contract, not a formalization of the
full Bondi accretion theorem. It gives local results for `1 < γ < 5/3`. A positive differentiable
steady spherical solution is assumed to satisfy continuity and Bernoulli, and
to reach the positive sonic speed. The conclusions are the sonic radius,
density and mass flux, together with the slope of a supplied normalized
transonic Mach branch. Global existence, uniqueness and far-field matching
are outside this child.
-/
set_option autoImplicit false
namespace Coelestis.Astrophysics

 theorem bondi_local_polytropic_sonic_relations {G M γ c ρinf Mdot : ℝ} {ρ v : ℝ → ℝ}
    (hγ : 1 < γ) (hγmax : γ < 5 / 3) (hc : 0 < c) (hi : 0 < ρinf)
    (hCont : ∀ x > 0, 4 * Real.pi * x ^ 2 * ρ x * v x = Mdot)
    (hBern : ∀ x > 0, v x ^ 2 / 2 + bondiSoundSq γ c ρinf (ρ x) / (γ - 1)
      - G * M / x = c ^ 2 / (γ - 1))
    {r ρ' v' : ℝ} (hr : 0 < r) (hp : 0 < ρ r) (hvpos : 0 < v r)
    (hρ : HasDerivAt ρ ρ' r) (hv : HasDerivAt v v' r)
    (hSonic : v r ^ 2 = bondiSoundSq γ c ρinf (ρ r)) :
    let b := 2 / (5 - 3 * γ)
    r = G * M / (2 * (b * c ^ 2)) ∧
      ρ r = ρinf * b ^ (1 / (γ - 1)) ∧
      Mdot = 4 * Real.pi * (b ^ (1 / (γ - 1)) / (4 * b ^ 2) * Real.sqrt b)
        * G ^ 2 * M ^ 2 * ρinf / c ^ 3 := by sorry

 theorem bondi_local_polytropic_sonic_slope (γ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3)
    (M : ℝ → ℝ) (hM : ∀ x : ℝ, 0 < x → IsBondiPolytropicMach γ x (M x)) :
    HasDerivAt M (-Real.sqrt ((5 - 3*γ)/2)) 1 := by sorry

end Coelestis.Astrophysics
