import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.CrossProduct
import Stoodfast.Fields.Optics.Fresnel

/-!
# EL-04 · Snell's law and the Fresnel equations from the boundary conditions (statement)

**Theory.** A monochromatic plane wave (vacuum wavenumber `k₀ = ω/c`) in a lossless dielectric of
refractive index `n₁` hits the plane interface `z = 0` with a second lossless dielectric of index
`n₂`, at angle `θᵢ` to the normal. It produces a reflected wave (angle `θᵣ`) and a transmitted wave
(angle `θₜ`). Maxwell's equations without surface charges or currents require the components of `E`
and of `H` tangential to the interface to be continuous.

1. *Phase matching.* Along the interface the three waves vary as `e^{i k_x x}` with tangential
   wavevector components `k₀n₁ sin θᵢ`, `k₀n₁ sin θᵣ`, `k₀n₂ sin θₜ`. A continuity condition
   `A e^{ipx} + B e^{iqx} = C e^{irx}` that holds at every `x`, with all three amplitudes nonzero,
   forces `p = q = r` (`phase_matching`); hence `θᵣ = θᵢ` (law of reflection) and
   `n₁ sin θᵢ = n₂ sin θₜ` (Snell's law). Below the critical angle, `|n₁ sin θᵢ| < n₂`, Snell's law
   has a real solution with `cos θₜ > 0` (`exists_refraction_angle`).
2. *Fresnel equations.* With the common phase factor removed, the interface conditions on the
   complex amplitudes are linear. For incident amplitude `1` they have exactly one solution,
   * s (TE, `E ∥ y`): `r_s = (n₁ cos θᵢ − n₂ cos θₜ)/(n₁ cos θᵢ + n₂ cos θₜ)`,
     `t_s = 2 n₁ cos θᵢ/(n₁ cos θᵢ + n₂ cos θₜ)`;
   * p (TM, `E` in the plane of incidence): `r_p = (n₂ cos θᵢ − n₁ cos θₜ)/(n₂ cos θᵢ + n₁ cos θₜ)`,
     `t_p = 2 n₁ cos θᵢ/(n₂ cos θᵢ + n₁ cos θₜ)`.
3. *Energy conservation.* With reflectance `R = |r|²` and transmittance
   `T = (n₂ cos θₜ)/(n₁ cos θᵢ) |t|²` (ratio of the normal components of the Poynting fluxes),
   `R + T = 1` for both polarizations.

**Setting and conventions.** Finite-dimensional: field amplitudes are vectors in `Fin 3 → ℂ`, the
interface is `z = 0`, the plane of incidence is `xz`, and all wavevectors are written in units of
`k₀`: incident `n₁(sin θᵢ, 0, cos θᵢ)`, reflected `n₁(sin θᵢ, 0, −cos θᵢ)` (the law of reflection is
built in once phase matching is done), transmitted `n₂(sin θₜ, 0, cos θₜ)`. Both media are
nonmagnetic (`μ = μ₀`), so `H = k × E/(μ₀ω)` with the same factor on both sides, which is dropped:
the magnetic condition is continuity of the tangential part of `k × E` (Mathlib's `crossProduct`).
The angle `θₜ` in the amplitude equations is a free real parameter; it is the Snell angle in
physical use, but the amplitude theorems do not need that. The p-polarization field vectors follow
the Born–Wolf / Hecht convention in which `H` of each wave points along `+y` for a positive amplitude
(other books flip the sign of `r_p`). Energy conservation assumes `n₁, n₂ > 0`, `cos θᵢ > 0` and a
real transmission angle with `cos θₜ ≥ 0` (below or exactly at the critical angle).

**Reused.** `Stoodfast.Fields.Optics.Fresnel.reflectance` (unpolarized reflectance formula for an
absorbing medium, Born–Wolf §14.2) and its dielectric limit `reflectance_dielectric`:
`stoodfast_reflectance_eq` shows that for `n₁ = 1`, `k = 0` and the Snell angle it equals
`(r_s² + r_p²)/2`. Mathlib: `crossProduct`, `Complex.exp` derivatives, `Real.injOn_sin`,
`Real.arcsin`.

**Not covered here.** Total internal reflection (`|n₁ sin θᵢ| > n₂`, complex `cos θₜ`, evanescent
wave, Goos–Hänchen and phase shifts), absorbing or magnetic media (`μ ≠ μ₀`), anisotropic media,
surface charges or currents, the continuity of the normal components of `D` and `B`, the derivation
of the jump conditions themselves from the integral form of Maxwell's equations and of the plane
waves from the wave equation (EL-06), Brewster's angle, and Snell's law from Fermat's principle
(EL-01). Phase matching is proved for one continuity condition with all three amplitudes nonzero;
the cases where a reflected or transmitted wave is absent are not analysed.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Electromagnetism/Fresnel.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id EL-04 (propositions
EL-04.1 – EL-04.11).
-/

namespace Coelestis.Electromagnetism

open Complex

/-- The phase factor `e^{i k x}` of a plane wave along the interface: `k` is the tangential
component of its wavevector and `x` the position along the interface (in the plane of incidence). -/
noncomputable def interfacePhase (k x : ℝ) : ℂ := Complex.exp (I * k * x)

/-- **Phase matching.** If incident, reflected and transmitted waves with nonzero amplitudes satisfy
a boundary condition `A e^{ipx} + B e^{iqx} = C e^{irx}` at every point `x` of the interface, their
tangential wavevector components are equal: `p = q = r`. -/
theorem phase_matching {A B C : ℂ} {p q r : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (h : ∀ x : ℝ, A * interfacePhase p x + B * interfacePhase q x = C * interfacePhase r x) :
    p = q ∧ q = r := by
  sorry

/-- **Snell's law and the law of reflection (sines).** Incident, reflected and transmitted plane
waves of vacuum wavenumber `k₀ ≠ 0` in media of indices `n₁ ≠ 0` and `n₂`, with angles `θᵢ`, `θᵣ`,
`θₜ` from the normal, have tangential wavevector components `k₀ n₁ sin θᵢ`, `k₀ n₁ sin θᵣ`,
`k₀ n₂ sin θₜ`. If their nonzero amplitudes satisfy a continuity condition at every point of the
interface, then `sin θᵣ = sin θᵢ` and `n₁ sin θᵢ = n₂ sin θₜ`. -/
theorem snell_law {k₀ n₁ n₂ θi θr θt : ℝ} {A B C : ℂ} (hk₀ : k₀ ≠ 0) (hn₁ : n₁ ≠ 0)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hbc : ∀ x : ℝ, A * interfacePhase (k₀ * n₁ * Real.sin θi) x +
      B * interfacePhase (k₀ * n₁ * Real.sin θr) x = C * interfacePhase (k₀ * n₂ * Real.sin θt) x) :
    Real.sin θr = Real.sin θi ∧ n₁ * Real.sin θi = n₂ * Real.sin θt := by
  sorry

/-- **Law of reflection.** Under the hypotheses of `snell_law`, with incidence and reflection
angles in `[−π/2, π/2]`, the angle of reflection equals the angle of incidence. -/
theorem law_of_reflection {k₀ n₁ n₂ θi θr θt : ℝ} {A B C : ℂ} (hk₀ : k₀ ≠ 0) (hn₁ : n₁ ≠ 0)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hθi : θi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hθr : θr ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hbc : ∀ x : ℝ, A * interfacePhase (k₀ * n₁ * Real.sin θi) x +
      B * interfacePhase (k₀ * n₁ * Real.sin θr) x = C * interfacePhase (k₀ * n₂ * Real.sin θt) x) :
    θr = θi := by
  sorry

/-- **Refraction angle below the critical angle.** If `|n₁ sin θᵢ| < n₂` (incidence below the
critical angle; the condition holds at every angle when `0 ≤ n₁ < n₂`), Snell's law has a real solution `θₜ` with
`cos θₜ > 0`: a transmitted wave travelling away from the interface. -/
theorem exists_refraction_angle {n₁ n₂ θi : ℝ} (hn₂ : 0 < n₂)
    (hcrit : |n₁ * Real.sin θi| < n₂) :
    ∃ θt : ℝ, n₁ * Real.sin θi = n₂ * Real.sin θt ∧ 0 < Real.cos θt := by
  sorry

/-- Wavevector (in units of the vacuum wavenumber `k₀ = ω/c`) of a wave in a medium of index `n`
travelling towards or away from the interface `z = 0` at angle `θ` to its normal `z`, in the plane
of incidence `xz`: `n (sin θ, 0, cos θ)`. Used for the incident and the transmitted wave. -/
noncomputable def forwardWavevector (n θ : ℝ) : Fin 3 → ℂ :=
  ![((n * Real.sin θ : ℝ) : ℂ), 0, ((n * Real.cos θ : ℝ) : ℂ)]

/-- Wavevector of the reflected wave: `n (sin θ, 0, −cos θ)`. -/
noncomputable def reflectedWavevector (n θ : ℝ) : Fin 3 → ℂ :=
  ![((n * Real.sin θ : ℝ) : ℂ), 0, -((n * Real.cos θ : ℝ) : ℂ)]

/-- Two vectors have equal components tangential to the interface `z = 0` (the `x` and `y`
components). -/
def TangentialEq (u v : Fin 3 → ℂ) : Prop := u 0 = v 0 ∧ u 1 = v 1

/-- The electromagnetic boundary conditions at the interface between two nonmagnetic media
(`μ = μ₀` on both sides) with no surface charges or currents, for the complex amplitudes at the
interface of incident (`kI`, `EI`), reflected (`kR`, `ER`) and transmitted (`kT`, `ET`) plane waves:
the tangential electric field and the tangential magnetic field `H = k × E / (μ₀ ω)` are continuous.
The common factor `1/(μ₀ ω)` (times `k₀`) is the same on both sides and is dropped. -/
def InterfaceConditions (kI kR kT EI ER ET : Fin 3 → ℂ) : Prop :=
  TangentialEq (EI + ER) ET ∧
    TangentialEq (crossProduct kI EI + crossProduct kR ER) (crossProduct kT ET)

/-- s (TE) polarization: the electric field is normal to the plane of incidence, `E ∥ y`. Incident
amplitude `1`, reflected amplitude `r`, transmitted amplitude `t`; incidence angle `θi` in the medium
of index `n₁`, transmission angle `θt` in the medium of index `n₂`. -/
def SPolarized (n₁ n₂ θi θt : ℝ) (r t : ℂ) : Prop :=
  InterfaceConditions (forwardWavevector n₁ θi) (reflectedWavevector n₁ θi) (forwardWavevector n₂ θt)
    ![0, 1, 0] ![0, r, 0] ![0, t, 0]

/-- p (TM) polarization: the electric field lies in the plane of incidence, perpendicular to its
wavevector, oriented so that the magnetic field of each wave points along `+y` for positive
amplitude: incident `(cos θi, 0, −sin θi)`, reflected `r (−cos θi, 0, −sin θi)`, transmitted
`t (cos θt, 0, −sin θt)` (the Born–Wolf / Hecht sign convention). -/
def PPolarized (n₁ n₂ θi θt : ℝ) (r t : ℂ) : Prop :=
  InterfaceConditions (forwardWavevector n₁ θi) (reflectedWavevector n₁ θi) (forwardWavevector n₂ θt)
    ![((Real.cos θi : ℝ) : ℂ), 0, -((Real.sin θi : ℝ) : ℂ)]
    ![-(r * ((Real.cos θi : ℝ) : ℂ)), 0, -(r * ((Real.sin θi : ℝ) : ℂ))]
    ![t * ((Real.cos θt : ℝ) : ℂ), 0, -(t * ((Real.sin θt : ℝ) : ℂ))]

/-- Fresnel amplitude reflection coefficient for s polarization,
`r_s = (n₁ cos θᵢ − n₂ cos θₜ)/(n₁ cos θᵢ + n₂ cos θₜ)`. -/
noncomputable def fresnelRs (n₁ n₂ θi θt : ℝ) : ℝ :=
  (n₁ * Real.cos θi - n₂ * Real.cos θt) / (n₁ * Real.cos θi + n₂ * Real.cos θt)

/-- Fresnel amplitude transmission coefficient for s polarization,
`t_s = 2 n₁ cos θᵢ/(n₁ cos θᵢ + n₂ cos θₜ)`. -/
noncomputable def fresnelTs (n₁ n₂ θi θt : ℝ) : ℝ :=
  2 * n₁ * Real.cos θi / (n₁ * Real.cos θi + n₂ * Real.cos θt)

/-- Fresnel amplitude reflection coefficient for p polarization,
`r_p = (n₂ cos θᵢ − n₁ cos θₜ)/(n₂ cos θᵢ + n₁ cos θₜ)`. -/
noncomputable def fresnelRp (n₁ n₂ θi θt : ℝ) : ℝ :=
  (n₂ * Real.cos θi - n₁ * Real.cos θt) / (n₂ * Real.cos θi + n₁ * Real.cos θt)

/-- Fresnel amplitude transmission coefficient for p polarization,
`t_p = 2 n₁ cos θᵢ/(n₂ cos θᵢ + n₁ cos θₜ)`. -/
noncomputable def fresnelTp (n₁ n₂ θi θt : ℝ) : ℝ :=
  2 * n₁ * Real.cos θi / (n₂ * Real.cos θi + n₁ * Real.cos θt)

/-- The factor converting `|t|²` into the transmittance (ratio of the normal components of the
transmitted and incident Poynting fluxes), `T = (n₂ cos θₜ)/(n₁ cos θᵢ) |t|²`. -/
noncomputable def transmittanceFactor (n₁ n₂ θi θt : ℝ) : ℝ :=
  n₂ * Real.cos θt / (n₁ * Real.cos θi)

/-- **Fresnel equations, s polarization.** When `n₁ cos θᵢ + n₂ cos θₜ ≠ 0`, the boundary conditions
for an s-polarized wave hold exactly for `r = r_s`, `t = t_s`. -/
theorem sPolarized_iff {n₁ n₂ θi θt : ℝ} {r t : ℂ}
    (hden : n₁ * Real.cos θi + n₂ * Real.cos θt ≠ 0) :
    SPolarized n₁ n₂ θi θt r t ↔
      r = (fresnelRs n₁ n₂ θi θt : ℂ) ∧ t = (fresnelTs n₁ n₂ θi θt : ℂ) := by
  sorry

/-- **Fresnel equations, p polarization.** When `n₂ cos θᵢ + n₁ cos θₜ ≠ 0`, the boundary conditions
for a p-polarized wave hold exactly for `r = r_p`, `t = t_p`. -/
theorem pPolarized_iff {n₁ n₂ θi θt : ℝ} {r t : ℂ}
    (hden : n₂ * Real.cos θi + n₁ * Real.cos θt ≠ 0) :
    PPolarized n₁ n₂ θi θt r t ↔
      r = (fresnelRp n₁ n₂ θi θt : ℂ) ∧ t = (fresnelTp n₁ n₂ θi θt : ℂ) := by
  sorry

/-- **Energy conservation, s polarization, coefficient form.** For real angles with `cos θᵢ > 0`
and `cos θₜ ≥ 0` (incidence below the critical angle, or exactly at it) and positive indices,
`R_s + T_s = r_s² + (n₂ cos θₜ)/(n₁ cos θᵢ) t_s² = 1`. -/
theorem fresnel_s_energy {n₁ n₂ θi θt : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hci : 0 < Real.cos θi) (hct : 0 ≤ Real.cos θt) :
    fresnelRs n₁ n₂ θi θt ^ 2 + transmittanceFactor n₁ n₂ θi θt * fresnelTs n₁ n₂ θi θt ^ 2 = 1 := by
  sorry

/-- **Energy conservation, p polarization, coefficient form.** Under the same hypotheses,
`R_p + T_p = r_p² + (n₂ cos θₜ)/(n₁ cos θᵢ) t_p² = 1`. -/
theorem fresnel_p_energy {n₁ n₂ θi θt : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hci : 0 < Real.cos θi) (hct : 0 ≤ Real.cos θt) :
    fresnelRp n₁ n₂ θi θt ^ 2 + transmittanceFactor n₁ n₂ θi θt * fresnelTp n₁ n₂ θi θt ^ 2 = 1 := by
  sorry

/-- **Energy conservation from the boundary conditions, s polarization.** Any amplitudes `r`, `t`
satisfying the s-polarized boundary conditions obey `|r|² + (n₂ cos θₜ)/(n₁ cos θᵢ) |t|² = 1`. -/
theorem sPolarized_energy {n₁ n₂ θi θt : ℝ} {r t : ℂ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hci : 0 < Real.cos θi) (hct : 0 ≤ Real.cos θt) (hbc : SPolarized n₁ n₂ θi θt r t) :
    Complex.normSq r + transmittanceFactor n₁ n₂ θi θt * Complex.normSq t = 1 := by
  sorry

/-- **Energy conservation from the boundary conditions, p polarization.** Any amplitudes `r`, `t`
satisfying the p-polarized boundary conditions obey `|r|² + (n₂ cos θₜ)/(n₁ cos θᵢ) |t|² = 1`. -/
theorem pPolarized_energy {n₁ n₂ θi θt : ℝ} {r t : ℂ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hci : 0 < Real.cos θi) (hct : 0 ≤ Real.cos θt) (hbc : PPolarized n₁ n₂ θi θt r t) :
    Complex.normSq r + transmittanceFactor n₁ n₂ θi θt * Complex.normSq t = 1 := by
  sorry

/-- **Agreement with Stoodfast's unpolarized reflectance.** For light incident from vacuum
(`n₁ = 1`) on a lossless dielectric of index `n` at angle `θ` (`cos θ > 0`), with the refraction
angle `θₜ` given by Snell's law `sin θ = n sin θₜ` and `cos θₜ > 0`, the unpolarized reflectance
`Stoodfast.Fields.Optics.Fresnel.reflectance n 0 θ` (Born–Wolf §14.2 formula at extinction
coefficient `k = 0`) equals `(r_s² + r_p²)/2`. -/
theorem stoodfast_reflectance_eq {n θ θt : ℝ} (hn : 0 < n) (hc : 0 < Real.cos θ)
    (hsnell : Real.sin θ = n * Real.sin θt) (hct : 0 < Real.cos θt) :
    Stoodfast.Fields.Optics.Fresnel.reflectance n 0 θ =
      (fresnelRs 1 n θ θt ^ 2 + fresnelRp 1 n θ θt ^ 2) / 2 := by
  sorry

end Coelestis.Electromagnetism

