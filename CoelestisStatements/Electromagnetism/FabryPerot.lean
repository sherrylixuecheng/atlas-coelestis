import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Stoodfast.Fields.Optics.Interference
import CoelestisStatements.Electromagnetism.Fresnel

/-!
# EL-23 · Fabry–Pérot transmission: the Airy function of a lossless etalon (statement)

**Theory.** A Fabry–Pérot etalon is a pair of parallel, partially reflecting mirrors. A plane
monochromatic wave entering it is reflected back and forth; each round trip multiplies the
amplitude by `q = ρ² e^{iδ}`, where `ρ` is the amplitude reflection coefficient of a mirror seen from
inside and `δ` the round-trip propagation phase (`δ = 4π n d cos θ / λ` for a gap of index `n`, thickness `d`,
internal angle `θ`). The transmitted beams are `τ, τq, τq², …`, with `τ` the product of the entrance
and exit transmission amplitudes. Summing the geometric series gives `τ/(1 − q)` and, for lossless
mirrors of intensity reflectance `R = |ρ|²` and `|τ| = 1 − R`, the transmittance is the Airy function

  `T = 1/(1 + F sin²(ψ/2))`,  `F = 4R/(1 − R)²` (coefficient of finesse),

where `ψ = δ + 2 arg ρ` includes the reflection phase. `T` is `2π`-periodic in `ψ` (free spectral
range `2π`), has peaks of height `1` at `ψ = 2πm` for `0 < R < 1`, minima `(1 − R)²/(1 + R)²`
half-way between, and falls to one half at `ψ = ±δ½`, `δ½ = 2 arcsin(1/√F)` (when `F ≥ 1`).
The finesse, free spectral range over full width at half maximum, is `2π/(2δ½)`; its ratio to
`𝓕 = π√F/2 = π√R/(1 − R)` tends to `1` as `R → 1⁻`.
For an uncoated dielectric slab, the mirrors are the two faces: with the EL-04 Fresnel coefficients
the Stokes relations `r' = −r`, `t t' = 1 − r²` hold, and the slab transmits `T = airy(r², δ)` for
either polarization.

**Setting.** Finite-dimensional: amplitudes are complex numbers, phases real numbers. `R` is a real
parameter with `0 ≤ R < 1` (or `0 < R < 1` where `F > 0` is needed); the hypothesis `|τ|² = (1 − R)²`
is losslessness of identical mirrors (`T_mirror = 1 − R`). The Airy function is Stoodfast's
`Stoodfast.Fields.Optics.Interference.airy R ψ = 1/(1 + 4R/(1 − R)² sin²(ψ/2))` and the Fresnel
coefficients are EL-04's `fresnelRs`, `fresnelTs`, `fresnelRp`, `fresnelTp`; the slab results assume
positive indices and positive cosines of the outside and inside angles. In the propagating-wave
interpretation the angles obey `n₁ sin θi = n₂ sin θt`; the algebraic slab identities do not require
this relation. The definition of `τ` omits a common one-pass phase factor of modulus one.

**Not covered here.** Absorbing mirrors or an absorbing gap, unequal mirrors (`R₁ ≠ R₂`), the
reflected intensity `1 − T` as a separate multiple-beam sum, finite beams, walk-off and
diffraction, non-monochromatic light and coherence length, the relation of `δ` to wavelength,
thickness and angle (only the round-trip phase appears), the derivation of the mirror coefficients
from Maxwell's equations beyond EL-04's single interface, and resolving power.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Electromagnetism/FabryPerot.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id EL-23 (propositions
EL-23.1 – EL-23.17).
-/

namespace Coelestis.Electromagnetism

open Complex Filter Topology Set
open Stoodfast.Fields.Optics.Interference (airy airy_resonance airy_antiresonance airy_le_one
  airy_pos)

/-- Round-trip factor `q = ρ² e^{iδ}` of the light bouncing once back and forth between the two
mirrors: two internal reflections of amplitude `ρ` and the round-trip propagation phase `δ`. -/
noncomputable def roundTrip (ρ : ℂ) (δ : ℝ) : ℂ := ρ ^ 2 * Complex.exp (δ * I)

/-- The `n`-th transmitted partial wave `τ qⁿ` (after `n` round trips); `τ` is the product of the
two mirror transmission amplitudes (a common one-pass phase factor of modulus one is absorbed). -/
noncomputable def etalonPartialWave (τ ρ : ℂ) (δ : ℝ) (n : ℕ) : ℂ := τ * roundTrip ρ δ ^ n

/-- Closed form `τ/(1 − ρ² e^{iδ})` of the total transmitted amplitude. -/
noncomputable def etalonAmplitude (τ ρ : ℂ) (δ : ℝ) : ℂ := τ / (1 - roundTrip ρ δ)

/-- Coefficient of finesse `F = 4R/(1 − R)²`. -/
noncomputable def coefficientOfFinesse (R : ℝ) : ℝ := 4 * R / (1 - R) ^ 2

/-- The high-reflectance approximation to the finesse `𝓕 = π √F / 2`. -/
noncomputable def finesse (R : ℝ) : ℝ := Real.pi * Real.sqrt (coefficientOfFinesse R) / 2

/-- Half-width at half maximum of a transmission peak, `δ½ = 2 arcsin(1/√F)`. -/
noncomputable def halfWidth (R : ℝ) : ℝ :=
  2 * Real.arcsin (1 / Real.sqrt (coefficientOfFinesse R))

/-- Exact finesse: free spectral range `2π` divided by the full width at half maximum `2 δ½`. -/
noncomputable def exactFinesse (R : ℝ) : ℝ := 2 * Real.pi / (2 * halfWidth R)

/-- **Multiple-beam sum.** If `‖ρ‖ < 1` the transmitted partial waves `τ (ρ² e^{iδ})ⁿ` sum to
`τ/(1 − ρ² e^{iδ})`. -/
theorem hasSum_etalonPartialWave (τ : ℂ) {ρ : ℂ} (hρ : ‖ρ‖ < 1) (δ : ℝ) :
    HasSum (etalonPartialWave τ ρ δ) (etalonAmplitude τ ρ δ) := by
  sorry

/-- For effective phase `ψ`, the Airy function is `1/(1 + F sin²(ψ/2))` with coefficient of finesse `F`. -/
theorem airy_eq_coefficientOfFinesse (R δ : ℝ) :
    airy R δ = 1 / (1 + coefficientOfFinesse R * Real.sin (δ / 2) ^ 2) := by
  sorry

/-- `|1 − ρ² e^{iδ}|² = (1 − R)² + 4R sin²((δ + 2 arg ρ)/2)` for `|ρ|² = R`. -/
theorem normSq_one_sub_roundTrip {ρ : ℂ} {R : ℝ} (hρ : Complex.normSq ρ = R) (δ : ℝ) :
    Complex.normSq (1 - roundTrip ρ δ) =
      (1 - R) ^ 2 + 4 * R * Real.sin ((δ + 2 * Complex.arg ρ) / 2) ^ 2 := by
  sorry

/-- **Airy transmission of a lossless etalon.** For identical lossless mirrors with internal
amplitude reflection `ρ`, `|ρ|² = R < 1`, and transmission product `τ` with `|τ|² = (1 − R)²`, the
transmittance `|τ/(1 − ρ² e^{iδ})|²` is the Airy function of the total round-trip phase
`δ + 2 arg ρ`. -/
theorem etalon_transmittance {τ ρ : ℂ} {R : ℝ} (hR1 : R < 1) (hρ : Complex.normSq ρ = R)
    (hτ : Complex.normSq τ = (1 - R) ^ 2) (δ : ℝ) :
    Complex.normSq (etalonAmplitude τ ρ δ) = airy R (δ + 2 * Complex.arg ρ) := by
  sorry

/-- **Free spectral range.** The Airy function is `2π`-periodic in the effective round-trip phase. -/
theorem airy_add_two_pi (R δ : ℝ) : airy R (δ + 2 * Real.pi) = airy R δ := by
  sorry

/-- **Stokes relations for the s-polarized Fresnel coefficients (EL-04).** Going back across the
interface reverses the sign of the reflection coefficient, `r_s' = −r_s`, and the product of the two
transmission coefficients is `t_s t_s' = 1 − r_s²`. -/
theorem fresnel_stokes_s {n₁ n₂ θi θt : ℝ}
    (hden : n₁ * Real.cos θi + n₂ * Real.cos θt ≠ 0) :
    fresnelRs n₂ n₁ θt θi = -fresnelRs n₁ n₂ θi θt ∧
      fresnelTs n₁ n₂ θi θt * fresnelTs n₂ n₁ θt θi = 1 - fresnelRs n₁ n₂ θi θt ^ 2 := by
  sorry

/-- **Stokes relations for the p-polarized Fresnel coefficients (EL-04).** `r_p' = −r_p` and
`t_p t_p' = 1 − r_p²`. -/
theorem fresnel_stokes_p {n₁ n₂ θi θt : ℝ}
    (hden : n₂ * Real.cos θi + n₁ * Real.cos θt ≠ 0) :
    fresnelRp n₂ n₁ θt θi = -fresnelRp n₁ n₂ θi θt ∧
      fresnelTp n₁ n₂ θi θt * fresnelTp n₂ n₁ θt θi = 1 - fresnelRp n₁ n₂ θi θt ^ 2 := by
  sorry

/-- **Uncoated dielectric etalon, s polarization.** A plane-parallel slab of index `n₂` in a medium
of index `n₁` (angles `θi` outside, `θt` inside, both cosines positive): with the EL-04 Fresnel
coefficients, internal reflection `r_s' = r_s(n₂ → n₁)` and transmission product
`t_s(n₁ → n₂) t_s(n₂ → n₁)`, the transmittance is the Airy function with `R = r_s²`. -/
theorem slab_transmittance_s {n₁ n₂ θi θt : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hci : 0 < Real.cos θi) (hct : 0 < Real.cos θt) (δ : ℝ) :
    Complex.normSq (etalonAmplitude
        ((fresnelTs n₁ n₂ θi θt * fresnelTs n₂ n₁ θt θi : ℝ) : ℂ) (fresnelRs n₂ n₁ θt θi : ℂ) δ) =
      airy (fresnelRs n₁ n₂ θi θt ^ 2) δ := by
  sorry

/-- **Uncoated dielectric etalon, p polarization.** As `slab_transmittance_s` with the
p-polarized Fresnel coefficients; the transmittance is the Airy function with `R = r_p²`. -/
theorem slab_transmittance_p {n₁ n₂ θi θt : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hci : 0 < Real.cos θi) (hct : 0 < Real.cos θt) (δ : ℝ) :
    Complex.normSq (etalonAmplitude
        ((fresnelTp n₁ n₂ θi θt * fresnelTp n₂ n₁ θt θi : ℝ) : ℂ) (fresnelRp n₂ n₁ θt θi : ℂ) δ) =
      airy (fresnelRp n₁ n₂ θi θt ^ 2) δ := by
  sorry

/-- **Transmission peaks.** For `0 < R < 1` the transmittance reaches `1` exactly at the resonances
`ψ = 2πm`, `m ∈ ℤ`, in effective phase. -/
theorem airy_eq_one_iff {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (δ : ℝ) :
    airy R δ = 1 ↔ ∃ m : ℤ, δ = 2 * Real.pi * m := by
  sorry

/-- **Peak height.** For `R ≥ 0` the largest transmittance is `1`. -/
theorem airy_isGreatest {R : ℝ} (hR0 : 0 ≤ R) : IsGreatest (Set.range (airy R)) 1 := by
  sorry

/-- **Transmission minimum.** For `0 ≤ R < 1` the smallest transmittance, reached half-way between
peaks (`ψ = π` in effective phase), is `(1 − R)²/(1 + R)² = 1/(1 + F)`. -/
theorem airy_isLeast {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    IsLeast (Set.range (airy R)) ((1 - R) ^ 2 / (1 + R) ^ 2) := by
  sorry

/-- **Half maximum.** For `0 < R < 1`, `T(ψ) = 1/2` exactly when `sin²(ψ/2) = 1/F` in effective phase. -/
theorem airy_eq_half_iff {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (δ : ℝ) :
    airy R δ = 1 / 2 ↔ Real.sin (δ / 2) ^ 2 = 1 / coefficientOfFinesse R := by
  sorry

/-- **Half-width.** When `F ≥ 1` (so that the transmittance does drop to one half), the
transmittance equals `1/2` at effective phase `ψ = ±δ½` with `δ½ = 2 arcsin(1/√F)`. -/
theorem airy_halfWidth {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hF : 1 ≤ coefficientOfFinesse R) :
    airy R (halfWidth R) = 1 / 2 ∧ airy R (-halfWidth R) = 1 / 2 := by
  sorry

/-- **Full width at half maximum.** Within one free spectral range around a peak (`|ψ| ≤ π` in
effective phase), the transmittance exceeds one half exactly for `|ψ| < δ½`. The peak's full
width at half maximum is `2 δ½` for `F ≥ 1`. -/
theorem half_lt_airy_iff {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hF : 1 ≤ coefficientOfFinesse R)
    {δ : ℝ} (hδ : |δ| ≤ Real.pi) :
    1 / 2 < airy R δ ↔ |δ| < halfWidth R := by
  sorry

/-- **The finesse in terms of `R`.** For `0 ≤ R < 1`, `𝓕 = π √F / 2 = π √R/(1 − R)`. -/
theorem finesse_eq {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    finesse R = Real.pi * Real.sqrt R / (1 - R) := by
  sorry

/-- **High-reflectance finesse asymptotic.** As `R → 1⁻` the
ratio of the exact finesse `2π/(2 δ½)` (free spectral range over full width at half maximum) to
`π √F / 2` tends to `1`. -/
theorem tendsto_exactFinesse_div_finesse :
    Tendsto (fun R => exactFinesse R / finesse R) (𝓝[<] 1) (𝓝 1) := by
  sorry

end Coelestis.Electromagnetism
