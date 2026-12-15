import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Analysis.Convolution
import ChemPaperLib.SpectroscopyAndPhotochemistry.Photophysics

/-!
# SP-12 · Doppler (Gaussian) and Voigt line broadening (statement)

**Theory.** A gas of non-interacting emitters of rest frequency `ν₀` and mass `m` at temperature
`T` has a one-dimensional Maxwell–Boltzmann distribution of the velocity component `v` along the
line of sight, `f(v) = √(m/(2π kB T)) e^{−m v²/(2 kB T)}`. To first order in `v/c` an emitter moving
with velocity `v` is seen at `ν = ν₀ (1 + v/c)`. The observed (inhomogeneous, Doppler) line is the
law of `ν`: a Gaussian centred at `ν₀` with standard deviation `σ_D = ν₀ √(kB T/(m c²))`,
normalized, with full width at half maximum `Δν_D = ν₀ √(8 kB T ln 2/(m c²))`. If every emitter in
addition has an independent homogeneous Lorentzian line of half-width `γ` (SP-02), the observed
profile is the convolution of the Gaussian with the Lorentzian, the Voigt profile. It is
nonnegative and normalized, it tends to the Gaussian as `γ → 0⁺` and to the Lorentzian as
`σ → 0⁺`.

**Setting and assumptions.** Frequencies are real numbers; `kB, T, m, c, ν₀ > 0` are explicit
hypotheses. The velocity distribution is the measure `maxwellVelocity kB T m` (Lebesgue measure
with density `maxwellDensity`); the Doppler line is its push-forward under `dopplerShift ν₀ c`.
Gaussians are Mathlib's `gaussianPDFReal` (`gaussLine σ ω₀` has variance `σ²`), the Lorentzian
is FormalChem's `lorenzAbs` (the SP-02 absorption line) with `T₂ = 1/γ`, divided by its area `π`,
and the Voigt profile is Mathlib's `convolution` with respect to Lebesgue measure. Both limits are
proved pointwise, at each fixed frequency `ν`, along `𝓝[>] 0` (widths tending to `0` from above).
The line is not required to be weak relative to `ν₀`: the first-order Doppler formula is taken
exactly, so the Gaussian has all of `ℝ` as support, including negative frequencies.

**Not covered here.** The identity `V(ν) = Re w(z) / (σ √(2π))` with the Faddeeva function
`w(z) = e^{−z²} erfc(−i z)`, `z = (ν − ν₀ + i γ)/(σ √2)`, is *not* stated or proved (Mathlib has
no Faddeeva function); uniform or `L¹` convergence in the limits; the relativistic (second-order)
Doppler shift; Dicke narrowing, speed-dependent and collisional (pressure) effects beyond a given
Lorentzian width; correlations between velocity and the homogeneous width.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Spectroscopy/DopplerVoigt.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id SP-12
(propositions SP-12.1–SP-12.14).
-/

namespace Coelestis.Spectroscopy

open MeasureTheory ProbabilityTheory Filter Topology Real
open ChemPaperLib.SpectroscopyAndPhotochemistry.Photophysics (lorenzAbs)

/-! ### Doppler broadening -/

/-- One-dimensional Maxwell–Boltzmann density of a velocity component `v` for emitters of mass
`m` at temperature `T` (`kB` is Boltzmann's constant):
`f(v) = √(m / (2π kB T)) · exp(−m v² / (2 kB T))`. -/
noncomputable def maxwellDensity (kB T m v : ℝ) : ℝ :=
  √(m / (2 * π * kB * T)) * exp (-(m * v ^ 2) / (2 * kB * T))

/-- The one-dimensional Maxwell–Boltzmann velocity distribution, as a measure on `ℝ`. -/
noncomputable def maxwellVelocity (kB T m : ℝ) : Measure ℝ :=
  volume.withDensity fun v => ENNReal.ofReal (maxwellDensity kB T m v)

/-- First-order Doppler shift: an emitter of rest frequency `ν₀` moving with velocity `v` along
the line of sight is seen at `ν₀ (1 + v / c)`. -/
noncomputable def dopplerShift (ν0 c v : ℝ) : ℝ := ν0 * (1 + v / c)

/-- Doppler width (standard deviation of the Gaussian line), `σ_D = ν₀ √(kB T / (m c²))`. -/
noncomputable def dopplerWidth (kB T m c ν0 : ℝ) : ℝ := ν0 * √(kB * T / (m * c ^ 2))

/-- The Doppler (Gaussian) line profile
`g_D(ν) = √(m c² / (2π kB T ν₀²)) · exp(−m c² (ν − ν₀)² / (2 kB T ν₀²))`. -/
noncomputable def dopplerProfile (kB T m c ν0 ν : ℝ) : ℝ :=
  √(m * c ^ 2 / (2 * π * kB * T * ν0 ^ 2)) *
    exp (-(m * c ^ 2 * (ν - ν0) ^ 2) / (2 * kB * T * ν0 ^ 2))

/-- Full width at half maximum of the Doppler line, `ν₀ √(8 kB T ln 2 / (m c²))`. -/
noncomputable def dopplerFWHM (kB T m c ν0 : ℝ) : ℝ := ν0 * √(8 * kB * T * log 2 / (m * c ^ 2))

/-! ### Lorentzian, Gaussian and Voigt profiles -/

/-- Normalized Lorentzian of half-width at half maximum `γ` centred at `ω₀`, built from
FormalChem's absorption line `lorenzAbs T₂ ω₀ ω = (1/T₂) / ((1/T₂)² + (ω − ω₀)²)` (SP-02) with
`T₂ = 1/γ`, divided by its area `π`. -/
noncomputable def lorentzLine (γ ω0 ω : ℝ) : ℝ := lorenzAbs γ⁻¹ ω0 ω / π

/-- Normalized Gaussian of standard deviation `σ` centred at `ω₀`
(Mathlib's `gaussianPDFReal ω₀ σ²`). -/
noncomputable def gaussLine (σ ω0 ω : ℝ) : ℝ :=
  gaussianPDFReal ω0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)) ω

/-- The Voigt profile: the convolution (Mathlib `convolution`, Lebesgue measure) of the Gaussian
of standard deviation `σ` centred at `ν₀` with the Lorentzian of half-width `γ` centred at `0`. -/
noncomputable def voigt (σ γ ν0 ν : ℝ) : ℝ :=
  convolution (gaussLine σ ν0) (lorentzLine γ 0) (ContinuousLinearMap.lsmul ℝ ℝ) volume ν

/-! ### Main results -/

/-- **Doppler line shape.** The push-forward of the one-dimensional Maxwell–Boltzmann
velocity distribution under the first-order Doppler shift `v ↦ ν₀ (1 + v / c)` is the measure with
density the Gaussian Doppler profile `dopplerProfile`. -/
theorem maxwellVelocity_map_dopplerShift {kB T m c ν0 : ℝ} (hkB : 0 < kB) (hT : 0 < T)
    (hm : 0 < m) (hc : 0 < c) (hν : 0 < ν0) :
    (maxwellVelocity kB T m).map (dopplerShift ν0 c) =
      volume.withDensity fun ν => ENNReal.ofReal (dopplerProfile kB T m c ν0 ν) := by
  sorry

/-- **The Doppler profile is Gaussian.** It is the normal density of mean `ν₀` and
standard deviation `σ_D = ν₀ √(kB T / (m c²))`. -/
theorem dopplerProfile_eq_gaussLine {kB T m c ν0 : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m)
    (hc : 0 < c) (hν : 0 < ν0) (ν : ℝ) :
    dopplerProfile kB T m c ν0 ν = gaussLine (dopplerWidth kB T m c ν0) ν0 ν := by
  sorry

/-- **Normalization of the Doppler profile.** `∫ g_D(ν) dν = 1`. -/
theorem integral_dopplerProfile {kB T m c ν0 : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m)
    (hc : 0 < c) (hν : 0 < ν0) : ∫ ν, dopplerProfile kB T m c ν0 ν = 1 := by
  sorry

/-- The Doppler profile is positive at every frequency. -/
theorem dopplerProfile_pos {kB T m c ν0 : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m)
    (hc : 0 < c) (hν : 0 < ν0) (ν : ℝ) : 0 < dopplerProfile kB T m c ν0 ν := by
  sorry

/-- **Maximum at line centre.** `g_D(ν) ≤ g_D(ν₀)`. -/
theorem dopplerProfile_le_center {kB T m c ν0 : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m)
    (hc : 0 < c) (hν : 0 < ν0) (ν : ℝ) :
    dopplerProfile kB T m c ν0 ν ≤ dopplerProfile kB T m c ν0 ν0 := by
  sorry

/-- **Doppler FWHM.** The profile equals half its maximum exactly at
`|ν − ν₀| = Δν_D / 2` with `Δν_D = ν₀ √(8 kB T ln 2 / (m c²))`. -/
theorem dopplerProfile_half_max_iff {kB T m c ν0 : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m)
    (hc : 0 < c) (hν : 0 < ν0) (ν : ℝ) :
    dopplerProfile kB T m c ν0 ν = dopplerProfile kB T m c ν0 ν0 / 2 ↔
      |ν - ν0| = dopplerFWHM kB T m c ν0 / 2 := by
  sorry

/-- The normalized Lorentzian in closed form, `γ / (π (γ² + (ω − ω₀)²))`. -/
theorem lorentzLine_eq (γ ω0 ω : ℝ) :
    lorentzLine γ ω0 ω = γ / (π * (γ ^ 2 + (ω - ω0) ^ 2)) := by
  sorry

/-- **Normalization of the Lorentzian.** `∫ L_γ = 1` for `γ > 0`. -/
theorem integral_lorentzLine {γ : ℝ} (hγ : 0 < γ) (ω0 : ℝ) : ∫ ω, lorentzLine γ ω0 ω = 1 := by
  sorry

/-- **Voigt profile as a Gaussian average of Lorentzians.**
`V(ν) = ∫ G_σ(x − ν₀) L_γ(ν − x) dx`: each emitter, shifted to `x`, contributes a Lorentzian
centred at `x`. -/
theorem voigt_eq_integral (σ γ ν0 ν : ℝ) :
    voigt σ γ ν0 ν = ∫ x, gaussLine σ ν0 x * lorentzLine γ x ν := by
  sorry

/-- **Doppler–Voigt profile.** With the Doppler width `σ_D`, the Voigt profile is the
average of Lorentzians over the thermal Doppler profile. -/
theorem voigt_doppler (kB T m c ν0 γ ν : ℝ) (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m)
    (hc : 0 < c) (hν : 0 < ν0) :
    voigt (dopplerWidth kB T m c ν0) γ ν0 ν =
      ∫ x, dopplerProfile kB T m c ν0 x * lorentzLine γ x ν := by
  sorry

/-- **Nonnegativity of the Voigt profile.** -/
theorem voigt_nonneg (σ : ℝ) {γ : ℝ} (hγ : 0 < γ) (ν0 ν : ℝ) : 0 ≤ voigt σ γ ν0 ν := by
  sorry

/-- **Normalization of the Voigt profile.** `∫ V(ν) dν = 1` for `σ ≠ 0`, `γ > 0`. -/
theorem integral_voigt {σ γ : ℝ} (hσ : σ ≠ 0) (hγ : 0 < γ) (ν0 : ℝ) :
    ∫ ν, voigt σ γ ν0 ν = 1 := by
  sorry

/-- **Gaussian limit.** For each fixed `ν`, the Voigt profile tends to the Gaussian
`G_σ(ν − ν₀)` as the Lorentzian half-width `γ → 0⁺` (pointwise convergence). -/
theorem tendsto_voigt_lorentzWidth_zero (σ ν0 ν : ℝ) :
    Tendsto (fun γ => voigt σ γ ν0 ν) (𝓝[>] 0) (𝓝 (gaussLine σ ν0 ν)) := by
  sorry

/-- **Lorentzian limit.** For each fixed `ν` and `γ > 0`, the Voigt profile tends to
the Lorentzian `L_γ(ν − ν₀)` as the Gaussian width `σ → 0⁺` (pointwise convergence). -/
theorem tendsto_voigt_dopplerWidth_zero {γ : ℝ} (hγ : 0 < γ) (ν0 ν : ℝ) :
    Tendsto (fun σ => voigt σ γ ν0 ν) (𝓝[>] 0) (𝓝 (lorentzLine γ ν0 ν)) := by
  sorry

end Coelestis.Spectroscopy
