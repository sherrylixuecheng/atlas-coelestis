import CoelestisStatements.Electromagnetism.Fresnel

/-!
# EL-04 supplement · Brewster angle and total internal reflection

**Theory.** (1) *Brewster angle.* For real indices `n₁ ≠ n₂` and incidence below the critical
angle, the p-polarized reflection coefficient `r_p` of EL-04 vanishes exactly when
`tan θᵢ = n₂/n₁`. (2) *Total internal reflection.* For `sin θᵢ > n₂/n₁` Snell's law
`n₁ sin θᵢ = n₂ sin θₜ` has no real angle; the transmitted wave is evanescent, with tangential
wavenumber `n₁ sin θᵢ` and normal component `n₂ cos θₜ`, where the complex transmitted cosine is
`cos θₜ = i √((n₁ sin θᵢ/n₂)² − 1)` (the root decaying into medium 2). The same tangential
boundary conditions as in EL-04 then give Fresnel coefficients with `|r_s| = |r_p| = 1`.

**Setting.** EL-04's plane interface `z = 0` between lossless nonmagnetic dielectrics, its
`InterfaceConditions` (continuity of tangential `E` and `k × E`), its incident and reflected
wavevectors and polarization conventions (Born–Wolf/Hecht sign convention for p). The transmitted
wave is described by a real tangential sine `σ` and a complex cosine `ζ`, wavevector
`n₂ (σ, 0, ζ)`; for a real angle `σ = sin θₜ`, `ζ = cos θₜ` it is EL-04's forward wavevector
(`sPolarizedC_real`, `pPolarizedC_real`).

**Assumptions** (explicit hypotheses): positive indices; Brewster: `n₁ ≠ n₂`,
`0 < θᵢ < π/2`, a real Snell angle with `cos θₜ > 0`; total internal reflection:
`cos θᵢ > 0` and `n₂ < n₁ sin θᵢ` (the unit modulus itself holds for every purely imaginary
transmitted cosine); for the p conditions with a complex cosine, `ζ² + σ² = 1`.

**Version.** Real indices, plane waves, amplitudes at the interface; the evanescent wave enters
only through its complex cosine.

**Not covered.** Goos–Hänchen shift and the phase of `r` under total internal reflection,
frustrated total internal reflection, absorbing media, the evanescent field profile and its
vanishing mean normal energy flux.

Catalogue parent EL-04 (extends EL-04.5 and EL-04.6; both items are listed under "Not covered" in
the parent note). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Complex

/-! ### Brewster angle -/

/-- **Brewster angle.** For positive, unequal indices, an incidence angle `0 < θᵢ < π/2` and a real
transmission angle obeying Snell's law with `cos θₜ > 0`, `r_p = 0` iff `tan θᵢ = n₂/n₁`. -/
theorem brewster_iff {n₁ n₂ θi θt : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hne : n₁ ≠ n₂)
    (hθpos : 0 < θi) (hθlt : θi < Real.pi / 2)
    (hSnell : n₁ * Real.sin θi = n₂ * Real.sin θt) (hct : 0 < Real.cos θt) :
    fresnelRp n₁ n₂ θi θt = 0 ↔ Real.tan θi = n₂ / n₁ := by
  sorry

/-! ### Complex transmitted cosine and total internal reflection -/

/-- Wavevector of the transmitted wave with real tangential sine `σ` and complex cosine `ζ`:
`n₂ (σ, 0, ζ)` (in units of `k₀`). -/
noncomputable def evanescentWavevector (n₂ σ : ℝ) (ζ : ℂ) : Fin 3 → ℂ :=
  ![((n₂ * σ : ℝ) : ℂ), 0, (n₂ : ℂ) * ζ]

/-- s-polarized interface conditions with a complex transmitted cosine `ζ`. -/
def SPolarizedC (n₁ n₂ θi σ : ℝ) (ζ r t : ℂ) : Prop :=
  InterfaceConditions (forwardWavevector n₁ θi) (reflectedWavevector n₁ θi)
    (evanescentWavevector n₂ σ ζ) ![0, 1, 0] ![0, r, 0] ![0, t, 0]

/-- p-polarized interface conditions with a complex transmitted cosine `ζ`; the transmitted field
is `t (ζ, 0, −σ)`, EL-04's convention with `cos θₜ ↦ ζ`, `sin θₜ ↦ σ`. -/
def PPolarizedC (n₁ n₂ θi σ : ℝ) (ζ r t : ℂ) : Prop :=
  InterfaceConditions (forwardWavevector n₁ θi) (reflectedWavevector n₁ θi)
    (evanescentWavevector n₂ σ ζ)
    ![((Real.cos θi : ℝ) : ℂ), 0, -((Real.sin θi : ℝ) : ℂ)]
    ![-(r * ((Real.cos θi : ℝ) : ℂ)), 0, -(r * ((Real.sin θi : ℝ) : ℂ))]
    ![t * ζ, 0, -(t * (σ : ℂ))]

/-- `r_s = (n₁ cos θᵢ − n₂ ζ)/(n₁ cos θᵢ + n₂ ζ)` with a complex transmitted cosine. -/
noncomputable def fresnelRsC (n₁ n₂ θi : ℝ) (ζ : ℂ) : ℂ :=
  (n₁ * Real.cos θi - n₂ * ζ) / (n₁ * Real.cos θi + n₂ * ζ)

/-- `t_s = 2 n₁ cos θᵢ/(n₁ cos θᵢ + n₂ ζ)`. -/
noncomputable def fresnelTsC (n₁ n₂ θi : ℝ) (ζ : ℂ) : ℂ :=
  2 * n₁ * Real.cos θi / (n₁ * Real.cos θi + n₂ * ζ)

/-- `r_p = (n₂ cos θᵢ − n₁ ζ)/(n₂ cos θᵢ + n₁ ζ)`. -/
noncomputable def fresnelRpC (n₁ n₂ θi : ℝ) (ζ : ℂ) : ℂ :=
  (n₂ * Real.cos θi - n₁ * ζ) / (n₂ * Real.cos θi + n₁ * ζ)

/-- `t_p = 2 n₁ cos θᵢ/(n₂ cos θᵢ + n₁ ζ)`. -/
noncomputable def fresnelTpC (n₁ n₂ θi : ℝ) (ζ : ℂ) : ℂ :=
  2 * n₁ * Real.cos θi / (n₂ * Real.cos θi + n₁ * ζ)

/-- The evanescent transmitted cosine `i √((n₁ sin θᵢ/n₂)² − 1)` beyond the critical angle. -/
noncomputable def tirCosine (n₁ n₂ θi : ℝ) : ℂ :=
  I * (√((n₁ * Real.sin θi / n₂) ^ 2 - 1) : ℝ)

/-- For a real transmission angle the complex s conditions are EL-04's `SPolarized`. -/
theorem sPolarizedC_real (n₁ n₂ θi θt : ℝ) (r t : ℂ) :
    SPolarizedC n₁ n₂ θi (Real.sin θt) (Real.cos θt) r t ↔ SPolarized n₁ n₂ θi θt r t := by
  sorry

/-- For a real transmission angle the complex p conditions are EL-04's `PPolarized`. -/
theorem pPolarizedC_real (n₁ n₂ θi θt : ℝ) (r t : ℂ) :
    PPolarizedC n₁ n₂ θi (Real.sin θt) (Real.cos θt) r t ↔ PPolarized n₁ n₂ θi θt r t := by
  sorry

/-- **Fresnel equations, s polarization, complex cosine.** -/
theorem sPolarizedC_iff {n₁ n₂ θi σ : ℝ} {ζ r t : ℂ}
    (hden : (n₁ * Real.cos θi : ℂ) + n₂ * ζ ≠ 0) :
    SPolarizedC n₁ n₂ θi σ ζ r t ↔ r = fresnelRsC n₁ n₂ θi ζ ∧ t = fresnelTsC n₁ n₂ θi ζ := by
  sorry

/-- **Fresnel equations, p polarization, complex cosine** (with `ζ² + σ² = 1`). -/
theorem pPolarizedC_iff {n₁ n₂ θi σ : ℝ} {ζ r t : ℂ}
    (hden : (n₂ * Real.cos θi : ℂ) + n₁ * ζ ≠ 0) (hUnit : ζ ^ 2 + (σ : ℂ) ^ 2 = 1) :
    PPolarizedC n₁ n₂ θi σ ζ r t ↔ r = fresnelRpC n₁ n₂ θi ζ ∧ t = fresnelTpC n₁ n₂ θi ζ := by
  sorry

/-- Beyond the critical angle, `ζ = tirCosine` and `σ = n₁ sin θᵢ / n₂` satisfy
`ζ² + σ² = 1` (complex Snell cosine) and `Im ζ > 0` (the transmitted wave decays into medium 2). -/
theorem tirCosine_spec {n₁ n₂ θi : ℝ} (hn₂ : 0 < n₂) (hTIR : n₂ < n₁ * Real.sin θi) :
    tirCosine n₁ n₂ θi ^ 2 + ((n₁ * Real.sin θi / n₂ : ℝ) : ℂ) ^ 2 = 1 ∧
      0 < (tirCosine n₁ n₂ θi).im := by
  sorry

/-- **Unit modulus with an imaginary transmitted cosine.** For `cos θᵢ > 0` and positive indices,
`|r_s| = |r_p| = 1` whenever the transmitted cosine is purely imaginary, `ζ = iκ` with `κ` real:
the numerator is the complex conjugate of the denominator. Beyond the critical angle the
transmitted cosine is of this form (`tirCosine_spec`). -/
theorem tir_norm_eq_one {n₁ n₂ θi : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hci : 0 < Real.cos θi) (κ : ℝ) :
    ‖fresnelRsC n₁ n₂ θi (I * κ)‖ = 1 ∧ ‖fresnelRpC n₁ n₂ θi (I * κ)‖ = 1 := by
  sorry

/-- **Total internal reflection from the boundary conditions.** For `cos θᵢ > 0` and
`n₂ < n₁ sin θᵢ`, every solution of the s- or p-polarized interface conditions with the
phase-matched evanescent transmitted wave (`σ = n₁ sin θᵢ/n₂`, `ζ = tirCosine`) reflects with
`|r| = 1`. -/
theorem total_internal_reflection {n₁ n₂ θi : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hci : 0 < Real.cos θi) (hTIR : n₂ < n₁ * Real.sin θi) (r t : ℂ) :
    (SPolarizedC n₁ n₂ θi (n₁ * Real.sin θi / n₂) (tirCosine n₁ n₂ θi) r t → ‖r‖ = 1) ∧
      (PPolarizedC n₁ n₂ θi (n₁ * Real.sin θi / n₂) (tirCosine n₁ n₂ θi) r t → ‖r‖ = 1) := by
  sorry

end Coelestis.Electromagnetism
