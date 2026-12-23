import Coelestis.Astrophysics.BondiPolytropic
import Coelestis.Astrophysics.BondiPolytropicSonicSlope

/-!
# AC-39 · Local polytropic Bondi sonic relations

Scope-closed proof of the local Bondi contract for `1 < γ < 5/3`: the
continuity and Bernoulli identities plus a positive differentiable sonic
crossing determine the local sonic radius, density and mass flux, while a
supplied normalized critical Mach branch has the stated sonic slope. This
does not construct a global transonic flow or prove far-field matching.
-/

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
        * G ^ 2 * M ^ 2 * ρinf / c ^ 3 := by
  exact bondi_polytropic_sonic hγ hγmax hc hi hCont hBern hr hp hvpos hρ hv hSonic

theorem bondi_local_polytropic_sonic_slope (γ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3)
    (M : ℝ → ℝ) (hM : ∀ x : ℝ, 0 < x → IsBondiPolytropicMach γ x (M x)) :
    HasDerivAt M (-Real.sqrt ((5 - 3*γ)/2)) 1 := by
  exact bondi_polytropic_sonic_derivative γ hγ₁ hγ₂ M hM

end Coelestis.Astrophysics
