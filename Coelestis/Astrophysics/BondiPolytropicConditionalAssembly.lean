import Coelestis.Astrophysics.BondiPolytropic
import Coelestis.Astrophysics.BondiTransonicProfiles

/-!
# AC-41 · Conditional polytropic Bondi assembly from a supplied Mach profile

For `1 < γ < 5/3`, sound speed at infinity `c > 0` and density at infinity
`ρinf > 0`, a supplied normalized Mach function `Mach` is combined with
physical profiles `ρ` and `v`. The hypotheses include: `Mach` satisfies the
polytropic profile relation at every `x > 0` (`hProfile`) and at `x = 1`
(`hNormBernoulli`), and has a prescribed derivative at `1` (`hSmooth`); the
continuity certificate `4π x² ρ v = Mdot` and the Bernoulli certificate hold
for all `x > 0`; and at a radius `r > 0` with `ρ r > 0`, `v r > 0` and
differentiable `ρ`, `v`, the flow is sonic, `v r ² = bondiSoundSq γ c ρinf (ρ r)`.
The conclusion is `Mach 1 = 1`, the sonic radius and density normalization,
and the mass-flux identity for `Mdot`.

Proof sketch: `Mach 1 = 1` is read off `hNormBernoulli`; the Bernoulli
certificate is simplified (the `x ^ 0` factors) and passed with the continuity
and sonic data to `bondi_polytropic_sonic`. The hypotheses `hProfile` and
`hSmooth` are part of the statement but are not used by the proof, and the
supplied Mach function is not linked to `ρ` or `v` by any hypothesis.

This is a conditional local assembly. It does not construct a global physical
field, prove far-field matching or uniqueness, or include the endpoint
`γ = 5/3`. Catalogue: AC-41 (proposition AC-41.1), scope-closed child of AC-16.
-/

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
  exact ⟨hMachOne, ⟨⟨hLocal.1, hLocal.2.1⟩, hLocal.2.2⟩⟩

end Coelestis.Astrophysics
