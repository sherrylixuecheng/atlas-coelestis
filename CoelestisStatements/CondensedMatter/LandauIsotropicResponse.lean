import CoelestisStatements.CondensedMatter.LandauFermiSurfaceDOS

/-!
# CD-97 · Isotropic static response from the quadratic Landau interaction

A three-dimensional, unpolarized, zero-temperature continuum liquid has a
common local inverse of the radial dispersion for both spins. In the uniform
mode, the interaction-energy density in the spin density deviations (x, y)
is quadratic in the total density x+y and spin imbalance x-y. Its partial
derivatives shift the quasiparticle energies. For a differentiable branch,
a perturbed spin Fermi ball is filled up to the energy cutoff after subtracting
that spin's shift. Differentiation yields the two coupled linear equations;
their sum and difference give the static density and spin responses.

The result uses the isotropic quadratic interaction model, continuum state
counting, and a local equilibrium branch. It does not derive the interaction
from a microscopic Hamiltonian or establish the existence of an interacting
branch or the Galilean relation for the mass.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.CondensedMatter

/-- Isotropic interaction-energy density in the deviations of the two spin densities. -/
noncomputable def landauIsotropicInteraction (N0 : ℝ) (Fs Fa : ℝ → ℝ)
    (x y : ℝ) : ℝ :=
  (landauF0 Fs * (x + y) ^ 2 + landauF0 Fa * (x - y) ^ 2) / (2 * N0)

/-- The spin-up and spin-down energy shifts are the partial derivatives of the
isotropic interaction-energy density. -/
theorem landau_isotropic_interaction_partials (N0 x y : ℝ)
    (Fs Fa : ℝ → ℝ) (hDOS : N0 ≠ 0) :
    HasDerivAt (fun z => landauIsotropicInteraction N0 Fs Fa z y)
      ((landauF0 Fs * (x + y) + landauF0 Fa * (x - y)) / N0) x ∧
    HasDerivAt (fun z => landauIsotropicInteraction N0 Fs Fa x z)
      ((landauF0 Fs * (x + y) - landauF0 Fa * (x - y)) / N0) y := by
  sorry

/-- The self-consistent spin occupations yield the density derivative and the
magnetization derivative for simultaneous chemical-potential and Zeeman probes. -/
theorem landau_isotropic_static_response
    {mass pF ħ εF μB H dμ dnUp dnDown : ℝ}
    (disp radius qUp qDown Fs Fa : ℝ → ℝ)
    (hm : 0 < mass) (hpF : 0 < pF) (hħ : 0 < ħ)
    (hFermi : radius εF = pF) (hRadius : ContinuousAt radius εF)
    (hDispersion : HasDerivAt disp (pF / mass) pF)
    (hInverse : ∀ᶠ e in 𝓝 εF, disp (radius e) = e)
    (hOriginUp : qUp 0 = 0) (hOriginDown : qDown 0 = 0)
    (hDUp : HasDerivAt qUp dnUp 0) (hDDown : HasDerivAt qDown dnDown 0)
    (hStableS : 0 < 1 + landauF0 Fs) (hStableA : 0 < 1 + landauF0 Fa)
    (hFillUp : ∀ᶠ t in 𝓝 (0 : ℝ),
      qUp t = (fermiBallParticleDensity ħ (radius (εF + t * (dμ + μB * H) -
        deriv (fun z => landauIsotropicInteraction (fermiDOS mass pF ħ) Fs Fa z (qDown t))
          (qUp t))) - fermiBallParticleDensity ħ pF) / 2)
    (hFillDown : ∀ᶠ t in 𝓝 (0 : ℝ),
      qDown t = (fermiBallParticleDensity ħ (radius (εF + t * (dμ - μB * H) -
        deriv (fun z => landauIsotropicInteraction (fermiDOS mass pF ħ) Fs Fa (qUp t) z)
          (qDown t))) - fermiBallParticleDensity ħ pF) / 2) :
    HasDerivAt (fun t => qUp t + qDown t)
      (fermiDOS mass pF ħ / (1 + landauF0 Fs) * dμ) 0 ∧
    HasDerivAt (fun t => μB * (qUp t - qDown t))
      (μB ^ 2 * fermiDOS mass pF ħ / (1 + landauF0 Fa) * H) 0 := by
  sorry

end Coelestis.CondensedMatter
