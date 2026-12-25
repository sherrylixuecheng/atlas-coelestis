import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# AC-29 · CMB temperature scaling: the Planck spectrum is preserved by free expansion

Theory. A photon gas that streams freely through an FLRW universe keeps a Planck
spectrum, and its temperature falls as `T ∝ 1/a`. Each photon's frequency redshifts
as `ν ∝ 1/a`. Photon number in a fixed comoving volume is conserved. So the photons
in the band `[ν₁, ν₂]` at scale factor `a₀` occupy the band `[r ν₁, r ν₂]`, with
`r = a₀ / a`, at scale factor `a`. Their number in a comoving volume is unchanged:
`a³ ∫_{r ν₁}^{r ν₂} N = a₀³ ∫_{ν₁}^{ν₂} N₀`, where `N` is the spectral photon number
density per unit frequency and per unit proper volume. When `N₀` is the Planck form
`N_T(ν) = (8π ν² / c³) / (exp(h ν / (k_B T)) - 1)`, the later spectrum is exactly the
Planck form at temperature `T a₀ / a`. The total number density then scales as `a⁻³`
and the total energy density `∫ h ν N(ν) dν` as `a⁻⁴`.

Setting and assumptions (explicit hypotheses):
* `h > 0`, `k_B > 0`, initial temperature `T₀ > 0`, scale factors `a₀ > 0` and `a > 0`
  (no differentiability or dynamics of the scale factor is used; only the two values);
* the later spectrum `N` is continuous on `ν > 0`;
* band conservation `hBand` for every band `0 < ν₁ ≤ ν₂`. This hypothesis carries both
  physical inputs: frequency redshift `ν ↦ (a₀/a) ν` and photon-number conservation.

Proof sketch. Substituting `x = r y` turns the left band integral into
`a³ r ∫_{ν₁}^{ν₂} N(r y) dy`. Differentiating both sides in `ν₂` (fundamental theorem
of calculus, using continuity) gives the pointwise law `N(r ν) = r² N₀(ν)`, since
`a₀³ = r³ a³`. For the Planck form, `r² N_T(ν / r) = N_{T r}(ν)` because
`h (ν/r) / (k_B T) = h ν / (k_B T r)`. The `a⁻³` and `a⁻⁴` laws follow by the change of
variables `ν = r x` on `(0, ∞)`.

Not covered: the geodesic derivation of `ν ∝ 1/a` (see AC-07 and AC-30) and the
derivation of number conservation from the Boltzmann (Liouville) equation; both are
packaged in `hBand`. The Stefan–Boltzmann value of the integrals (their finiteness and
the `π⁴/15` constant) is not used: the scaling identities hold for the Lebesgue integrals
as defined, whatever their value. Physlib's `BlackBody.spectralRadiance` (AM-16) is not
imported; the energy density here is `4π/c` times that radiance, stated with `h`, `c`,
`k_B` as real parameters. Interactions, decoupling and spectral distortions are outside
scope.

Catalogue id: AC-29 (proposed).
-/

namespace Coelestis.Astrophysics

open MeasureTheory Filter Topology

/-- Bose–Einstein (Planck) occupation number `1 / (exp(h ν / (k_B T)) - 1)` of a photon
mode of frequency `ν` at temperature `T`. -/
noncomputable def planckOccupation (h kB ν T : ℝ) : ℝ :=
  1 / (Real.exp (h * ν / (kB * T)) - 1)

/-- Planck spectral photon number density per unit frequency:
`(8π ν² / c³) · planckOccupation`. -/
noncomputable def planckNumberDensity (h c kB T ν : ℝ) : ℝ :=
  8 * Real.pi * ν ^ 2 / c ^ 3 * planckOccupation h kB ν T

/-- Total photon number density `∫_{ν>0} N(ν) dν` of a spectrum `N`. -/
noncomputable def radiationNumberDensity (N : ℝ → ℝ) : ℝ :=
  ∫ ν in Set.Ioi (0 : ℝ), N ν

/-- Total radiation energy density `∫_{ν>0} h ν N(ν) dν` of a spectrum `N`. -/
noncomputable def radiationEnergyDensity (h : ℝ) (N : ℝ → ℝ) : ℝ :=
  ∫ ν in Set.Ioi (0 : ℝ), h * ν * N ν

/-- Redshifting a mode frequency by `1/r` at temperature `T` gives the same occupation
as the unshifted frequency at temperature `T r`. -/
theorem planckOccupation_redshift (h kB T r ν : ℝ) :
    planckOccupation h kB (ν / r) T = planckOccupation h kB ν (T * r) := by
  sorry

/-- The redshifted Planck spectrum, rescaled by the band compression `r²`, is the Planck
spectrum at temperature `T r`. -/
theorem planckNumberDensity_redshift {h c kB T r : ℝ} (hr : r ≠ 0) (ν : ℝ) :
    r ^ 2 * planckNumberDensity h c kB T (ν / r) = planckNumberDensity h c kB (T * r) ν := by
  sorry

/-- The Planck spectral number density is continuous at positive frequencies. -/
theorem planckNumberDensity_continuousOn {h c kB T : ℝ} (hh : 0 < h) (hkB : 0 < kB)
    (hT : 0 < T) : ContinuousOn (planckNumberDensity h c kB T) (Set.Ioi 0) := by
  sorry

/-- Free streaming with photon-number conservation. If every band `[ν₁, ν₂]` with
`0 < ν₁ ≤ ν₂` at scale factor `a₀` is carried to `[(a₀/a) ν₁, (a₀/a) ν₂]` at scale
factor `a` with the same photon number per comoving volume, and both spectra are
continuous at positive frequencies, then `N((a₀/a) ν) = (a₀/a)² N₀(ν)`. -/
theorem streamed_spectrum_of_band_conservation {a₀ a : ℝ} (N₀ N : ℝ → ℝ)
    (ha₀ : 0 < a₀) (ha : 0 < a)
    (hN₀cont : ContinuousOn N₀ (Set.Ioi 0)) (hNcont : ContinuousOn N (Set.Ioi 0))
    (hBand : ∀ ν₁ ν₂ : ℝ, 0 < ν₁ → ν₁ ≤ ν₂ →
      a ^ 3 * (∫ x in (a₀ / a) * ν₁..(a₀ / a) * ν₂, N x) = a₀ ^ 3 * ∫ x in ν₁..ν₂, N₀ x)
    {ν : ℝ} (hν : 0 < ν) :
    N ((a₀ / a) * ν) = (a₀ / a) ^ 2 * N₀ ν := by
  sorry

/-- **CMB temperature scaling.** If a Planck spectrum at temperature `T₀` and scale factor
`a₀` streams freely (frequency redshift `ν ∝ 1/a` and conserved photon number per comoving
volume, packaged as band conservation), the spectrum at scale factor `a` is the Planck
spectrum at temperature `T₀ a₀ / a` at every positive frequency. -/
theorem cmb_planck_spectrum_of_free_streaming {h c kB T₀ a₀ a : ℝ} (N : ℝ → ℝ)
    (hh : 0 < h) (hkB : 0 < kB) (hT₀ : 0 < T₀) (ha₀ : 0 < a₀) (ha : 0 < a)
    (hNcont : ContinuousOn N (Set.Ioi 0))
    (hBand : ∀ ν₁ ν₂ : ℝ, 0 < ν₁ → ν₁ ≤ ν₂ →
      a ^ 3 * (∫ x in (a₀ / a) * ν₁..(a₀ / a) * ν₂, N x) =
        a₀ ^ 3 * ∫ x in ν₁..ν₂, planckNumberDensity h c kB T₀ x) :
    ∀ ν : ℝ, 0 < ν → N ν = planckNumberDensity h c kB (T₀ * (a₀ / a)) ν := by
  sorry

/-- The CMB temperature times the scale factor is constant: `(T₀ a₀ / a) · a = T₀ a₀`. -/
theorem cmb_temperature_mul_scaleFactor {T₀ a₀ a : ℝ} (ha : a ≠ 0) :
    T₀ * (a₀ / a) * a = T₀ * a₀ := by
  sorry

/-- The total photon number density of a Planck spectrum scales as `T³`. -/
theorem planck_numberDensity_scaling {h c kB T r : ℝ} (hr : 0 < r) :
    radiationNumberDensity (planckNumberDensity h c kB (T * r)) =
      r ^ 3 * radiationNumberDensity (planckNumberDensity h c kB T) := by
  sorry

/-- The total energy density of a Planck spectrum scales as `T⁴`. -/
theorem planck_energyDensity_scaling {h c kB T r : ℝ} (hr : 0 < r) :
    radiationEnergyDensity h (planckNumberDensity h c kB (T * r)) =
      r ^ 4 * radiationEnergyDensity h (planckNumberDensity h c kB T) := by
  sorry

/-- Under free streaming the photon number density of the CMB scales as `a⁻³`:
`n(a) = (a₀/a)³ n(a₀)`. -/
theorem cmb_numberDensity_scaling {h c kB T₀ a₀ a : ℝ} (N : ℝ → ℝ)
    (hh : 0 < h) (hkB : 0 < kB) (hT₀ : 0 < T₀) (ha₀ : 0 < a₀) (ha : 0 < a)
    (hNcont : ContinuousOn N (Set.Ioi 0))
    (hBand : ∀ ν₁ ν₂ : ℝ, 0 < ν₁ → ν₁ ≤ ν₂ →
      a ^ 3 * (∫ x in (a₀ / a) * ν₁..(a₀ / a) * ν₂, N x) =
        a₀ ^ 3 * ∫ x in ν₁..ν₂, planckNumberDensity h c kB T₀ x) :
    radiationNumberDensity N =
      (a₀ / a) ^ 3 * radiationNumberDensity (planckNumberDensity h c kB T₀) := by
  sorry

/-- Under free streaming the radiation energy density of the CMB scales as `a⁻⁴`:
`ρ(a) = (a₀/a)⁴ ρ(a₀)`. -/
theorem cmb_energyDensity_scaling {h c kB T₀ a₀ a : ℝ} (N : ℝ → ℝ)
    (hh : 0 < h) (hkB : 0 < kB) (hT₀ : 0 < T₀) (ha₀ : 0 < a₀) (ha : 0 < a)
    (hNcont : ContinuousOn N (Set.Ioi 0))
    (hBand : ∀ ν₁ ν₂ : ℝ, 0 < ν₁ → ν₁ ≤ ν₂ →
      a ^ 3 * (∫ x in (a₀ / a) * ν₁..(a₀ / a) * ν₂, N x) =
        a₀ ^ 3 * ∫ x in ν₁..ν₂, planckNumberDensity h c kB T₀ x) :
    radiationEnergyDensity h N =
      (a₀ / a) ^ 4 * radiationEnergyDensity h (planckNumberDensity h c kB T₀) := by
  sorry

end Coelestis.Astrophysics
