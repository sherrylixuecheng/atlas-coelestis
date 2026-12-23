import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Single-mode Purcell enhancement (AM-26)

A weakly coupled two-level electric dipole emits into an isolated cavity resonance with
a Lorentzian density of states per unit angular frequency. The reference is an infinite,
isotropic, homogeneous nondispersive medium with the same positive refractive index.
The cavity mode volume is normalized at the electric-field maximum, and the dipole
orientation and position enter through a dimensionless squared overlap.

Fermi's golden rule is a hypothesis: the two rates are proportional to their respective
dipole-projected mode densities with the same positive prefactor. The homogeneous density
includes the (1/3) average over dipole projections for the two transverse polarizations.
At resonance and unit overlap, evaluating the Lorentzian and substituting the
linewidth and wavelength identities gives the standard Purcell factor. This model concerns
the emission into the selected mode. Background channels, local-field corrections,
frequency dispersion and strong-coupling dynamics are outside its scope.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

/-- Single-mode Lorentzian density at angular frequency `ω`, centered at `ωc`, with
positive full width at half maximum `κ`. -/
noncomputable def purcellLorentzianDensity (ω ωc κ : ℝ) : ℝ :=
  (κ / 2) / (Real.pi * ((ω - ωc) ^ 2 + (κ / 2) ^ 2))

/-- Dipole-projected homogeneous density per volume and angular frequency. The phase
velocity is `c / n`, where `c` is the vacuum speed of light and `n` is the index. -/
noncomputable def purcellHomogeneousDensity (ω c n : ℝ) : ℝ :=
  ω ^ 2 / (3 * Real.pi ^ 2 * (c / n) ^ 3)

/-- At resonance and unit squared overlap, the single-mode rate divided by the
homogeneous-medium rate is the Purcell factor. Here `wavelength` is the vacuum wavelength, `V`
the mode volume, `Q` the quality factor, and `K` the common golden-rule prefactor. -/
theorem purcell_enhancement_on_resonance
    (ω ωc κ Q V wavelength c n η K cavityRate bulkRate : ℝ)
    (hω : 0 < ω) (hκ : 0 < κ) (hV : 0 < V) (hc : 0 < c) (hn : 0 < n) (hK : 0 < K)
    (hResonance : ω = ωc) (hOverlap : η = 1)
    (hQuality : Q = ωc / κ) (hWavelength : wavelength = 2 * Real.pi * c / ω)
    (hCavityRate : cavityRate = K * (η * purcellLorentzianDensity ω ωc κ / V))
    (hBulkRate : bulkRate = K * purcellHomogeneousDensity ω c n) :
    cavityRate / bulkRate = 3 / (4 * Real.pi ^ 2) * (wavelength / n) ^ 3 * Q / V := by
  subst ωc
  rw [hCavityRate, hBulkRate, hOverlap, hQuality, hWavelength]
  simp only [one_mul, purcellLorentzianDensity, purcellHomogeneousDensity,
    sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
  field_simp [hω.ne', hκ.ne', hV.ne', hc.ne', hn.ne', hK.ne', Real.pi_ne_zero]
  ring

end Coelestis.AMOPhysics
