import CoelestisStatements.Astrophysics.BondiPolytropicConditionalAssembly

set_option autoImplicit false

namespace Coelestis.Astrophysics

theorem bondi_polytropic_conditional_assembly
    {G M γ c ρinf Mdot : ℝ} {ρ v : ℝ → ℝ} (Mach : ℝ → ℝ)
    (hγ : 1 < γ) (hγmax : γ < 5 / 3) (hc : 0 < c) (hi : 0 < ρinf)
    (hProfile : ∀ x : ℝ, 0 < x → IsBondiPolytropicProfileAt γ x (Mach x))
    (hSmooth : HasDerivAt Mach (-Real.sqrt ((5 - 3 * γ) / 2)) 1)
    (hNormBernoulli : IsBondiPolytropicProfileAt γ 1 (Mach 1))
    (hCont : ∀ x > 0, 4 * Real.pi * x ^ 2 * ρ x * v x = Mdot)
    (hBern : ∀ x > 0, x ^ 0 * (v x ^ 2 / 2 + bondiSoundSq γ c ρinf (ρ x) /
      (γ - 1) - G * M / x) = x ^ 0 * (c ^ 2 / (γ - 1)))
    {r ρ' v' : ℝ} (hr : 0 < r) (hp : 0 < ρ r) (hvpos : 0 < v r)
    (hρ : HasDerivAt ρ ρ' r) (hv : HasDerivAt v v' r)
    (hSonic : v r ^ 2 = bondiSoundSq γ c ρinf (ρ r)) :
    Mach 1 = 1 ∧
      (r = G * M / (2 * ((2 / (5 - 3 * γ)) * c ^ 2)) ∧
        ρ r = ρinf * (2 / (5 - 3 * γ)) ^ (1 / (γ - 1))) ∧
      Mdot = 4 * Real.pi * ((2 / (5 - 3 * γ)) ^ (1 / (γ - 1)) /
        (4 * (2 / (5 - 3 * γ)) ^ 2) * Real.sqrt (2 / (5 - 3 * γ))) *
        G ^ 2 * M ^ 2 * ρinf / c ^ 3 := by
  have hMachOne : Mach 1 = 1 := hNormBernoulli.2.2.2.2 rfl
  have hBern' : ∀ x > 0, v x ^ 2 / 2 + bondiSoundSq γ c ρinf (ρ x) /
      (γ - 1) - G * M / x = c ^ 2 / (γ - 1) := by
    intro x hx
    simpa using hBern x hx
  have hLocal := bondi_polytropic_sonic hγ hγmax hc hi hCont hBern' hr hp hvpos hρ hv hSonic
  simpa [hMachOne] using And.intro hMachOne hLocal

end Coelestis.Astrophysics
