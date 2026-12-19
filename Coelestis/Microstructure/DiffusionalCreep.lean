import Mathlib.Tactic

/-!
# MK-18 and MK-19 · Linear diffusional creep in equiaxed grains

The vacancy chemical-potential difference is stress times atomic volume. Divide by
the diffusion length (grain size) and multiply by the diffusivity over thermal
energy to obtain the flux. The strain rate converts the flux across opposing faces
into a length change per grain size. For boundary diffusion, only the fraction
`δ / d` of the cross section participates. The geometry factors are absorbed into
the effective diffusivities. These are reduced flux balances for small stresses,
not solutions of a spatial vacancy diffusion or grain accommodation problem.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

/-- Lattice diffusion across an equiaxed grain gives the Herring inverse-square law. -/
theorem nabarro_herring_creep (σ Ω D kT d Δμ gradient flux strainRate : ℝ)
    (hd : 0 < d) (hkT : 0 < kT)
    (hpotential : Δμ = σ * Ω) (hgradient : gradient = Δμ / d)
    (hflux : flux = D / kT * gradient) (hstrain : strainRate = flux / d) :
    strainRate = σ * Ω * D / (kT * d ^ 2) := by
  rw [hstrain, hflux, hgradient, hpotential]
  field_simp

/-- Restriction of the flux to the grain-boundary fraction gives Coble's inverse-cube law. -/
theorem coble_creep (σ Ω δ D kT d Δμ gradient flux strainRate : ℝ)
    (hd : 0 < d) (hkT : 0 < kT)
    (hpotential : Δμ = σ * Ω) (hgradient : gradient = Δμ / d)
    (hflux : flux = D / kT * gradient) (hstrain : strainRate = (δ / d) * flux / d) :
    strainRate = σ * Ω * δ * D / (kT * d ^ 3) := by
  rw [hstrain, hflux, hgradient, hpotential]
  field_simp

end Coelestis.Microstructure
