import Coelestis.Electromagnetism.Fresnel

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
  have hc : 0 < Real.cos θi :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθlt⟩
  have hs : 0 < Real.sin θi :=
    Real.sin_pos_of_pos_of_lt_pi hθpos (by linarith [Real.pi_pos])
  have hden : 0 < n₂ * Real.cos θi + n₁ * Real.cos θt := by positivity
  rw [fresnelRp, div_eq_zero_iff, or_iff_left hden.ne', sub_eq_zero, Real.tan_eq_sin_div_cos,
    div_eq_div_iff hc.ne' hn₁.ne', mul_comm (Real.sin θi) n₁]
  have hi := Real.sin_sq_add_cos_sq θi
  have ht := Real.sin_sq_add_cos_sq θt
  set c := Real.cos θi
  set s := Real.sin θi
  set ct := Real.cos θt
  set st := Real.sin θt
  -- `(n₂ n₁ cos θₜ)² = n₁² (n₂² − n₁² sin² θᵢ)`
  have key : (n₂ * (n₁ * ct)) ^ 2 = n₁ ^ 2 * (n₂ ^ 2 - n₁ ^ 2 * s ^ 2) := by
    have : n₁ ^ 2 * s ^ 2 = n₂ ^ 2 * st ^ 2 := by rw [← mul_pow, ← mul_pow, hSnell]
    linear_combination n₁ ^ 2 * n₂ ^ 2 * ht + n₁ ^ 2 * this
  constructor
  · intro h
    -- square, then factor `(n₂² − n₁²)(n₂² c² − n₁² s²) = 0`
    have h2 : (n₂ ^ 2 - n₁ ^ 2) * ((n₂ * c) ^ 2 - (n₁ * s) ^ 2) = 0 := by
      have : (n₂ * (n₂ * c)) ^ 2 = n₁ ^ 2 * (n₂ ^ 2 - n₁ ^ 2 * s ^ 2) := by rw [h]; exact key
      linear_combination this - n₂ ^ 2 * n₁ ^ 2 * hi
    have hsq : n₂ ^ 2 - n₁ ^ 2 ≠ 0 := by
      intro h0
      have : n₁ = n₂ := by nlinarith
      exact hne this
    have h3 := (mul_eq_zero.mp h2).resolve_left hsq
    have h4 : (n₁ * s) ^ 2 = (n₂ * c) ^ 2 := by linarith
    have := (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h4
    linarith
  · intro h
    have h5 : (n₂ * (n₁ * ct)) ^ 2 = (n₂ * (n₂ * c)) ^ 2 := by
      rw [key]
      have : (n₁ * s) ^ 2 = (n₂ * c) ^ 2 := by rw [h]
      linear_combination (-(n₁ ^ 2 * n₂ ^ 2)) * hi + (n₂ ^ 2 - n₁ ^ 2) * this
    have := (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h5
    have := mul_left_cancel₀ hn₂.ne' this
    linarith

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

private lemma sPolarizedC_iff_eqs (n₁ n₂ θi σ : ℝ) (ζ r t : ℂ) :
    SPolarizedC n₁ n₂ θi σ ζ r t ↔
      1 + r = t ∧ (n₁ * Real.cos θi : ℂ) * (1 - r) = (n₂ * ζ) * t := by
  simp only [SPolarizedC, InterfaceConditions, TangentialEq, forwardWavevector,
    reflectedWavevector, evanescentWavevector, cross_apply, Pi.add_apply]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  intro _
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

private lemma pPolarizedC_iff_eqs (n₁ n₂ θi σ : ℝ) (ζ r t : ℂ) (hUnit : ζ ^ 2 + (σ : ℂ) ^ 2 = 1) :
    PPolarizedC n₁ n₂ θi σ ζ r t ↔
      (Real.cos θi : ℂ) * (1 - r) = ζ * t ∧ (n₁ : ℂ) * (1 + r) = (n₂ : ℂ) * t := by
  have hi : (Real.sin θi : ℂ) ^ 2 + (Real.cos θi : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θi
  simp only [PPolarizedC, InterfaceConditions, TangentialEq, forwardWavevector,
    reflectedWavevector, evanescentWavevector, cross_apply, Pi.add_apply]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1,
      by linear_combination h2 - (n₁ * (1 + r) : ℂ) * hi + (n₂ * t : ℂ) * hUnit⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1,
      by linear_combination h2 + (n₁ * (1 + r) : ℂ) * hi - (n₂ * t : ℂ) * hUnit⟩

/-- For a real transmission angle the complex s conditions are EL-04's `SPolarized`. -/
theorem sPolarizedC_real (n₁ n₂ θi θt : ℝ) (r t : ℂ) :
    SPolarizedC n₁ n₂ θi (Real.sin θt) (Real.cos θt) r t ↔ SPolarized n₁ n₂ θi θt r t := by
  have : evanescentWavevector n₂ (Real.sin θt) (Real.cos θt) = forwardWavevector n₂ θt := by
    simp only [evanescentWavevector, forwardWavevector, Complex.ofReal_mul]
  rw [SPolarizedC, SPolarized, this]

/-- For a real transmission angle the complex p conditions are EL-04's `PPolarized`. -/
theorem pPolarizedC_real (n₁ n₂ θi θt : ℝ) (r t : ℂ) :
    PPolarizedC n₁ n₂ θi (Real.sin θt) (Real.cos θt) r t ↔ PPolarized n₁ n₂ θi θt r t := by
  have : evanescentWavevector n₂ (Real.sin θt) (Real.cos θt) = forwardWavevector n₂ θt := by
    simp only [evanescentWavevector, forwardWavevector, Complex.ofReal_mul]
  rw [PPolarizedC, PPolarized, this]

/-- **Fresnel equations, s polarization, complex cosine.** -/
theorem sPolarizedC_iff {n₁ n₂ θi σ : ℝ} {ζ r t : ℂ}
    (hden : (n₁ * Real.cos θi : ℂ) + n₂ * ζ ≠ 0) :
    SPolarizedC n₁ n₂ θi σ ζ r t ↔ r = fresnelRsC n₁ n₂ θi ζ ∧ t = fresnelTsC n₁ n₂ θi ζ := by
  rw [sPolarizedC_iff_eqs, fresnelRsC, fresnelTsC]
  constructor
  · rintro ⟨h1, h2⟩
    subst h1
    have hr : r = (n₁ * Real.cos θi - n₂ * ζ) / (n₁ * Real.cos θi + n₂ * ζ) := by
      rw [eq_div_iff hden]; linear_combination -h2
    refine ⟨hr, ?_⟩
    rw [hr]; field_simp; ring
  · rintro ⟨hr, ht⟩
    subst hr ht
    constructor
    · field_simp; ring
    · field_simp; ring

/-- **Fresnel equations, p polarization, complex cosine** (with `ζ² + σ² = 1`). -/
theorem pPolarizedC_iff {n₁ n₂ θi σ : ℝ} {ζ r t : ℂ}
    (hden : (n₂ * Real.cos θi : ℂ) + n₁ * ζ ≠ 0) (hUnit : ζ ^ 2 + (σ : ℂ) ^ 2 = 1) :
    PPolarizedC n₁ n₂ θi σ ζ r t ↔ r = fresnelRpC n₁ n₂ θi ζ ∧ t = fresnelTpC n₁ n₂ θi ζ := by
  rw [pPolarizedC_iff_eqs _ _ _ _ _ _ _ hUnit, fresnelRpC, fresnelTpC]
  constructor
  · rintro ⟨h1, h2⟩
    have hr : r = (n₂ * Real.cos θi - n₁ * ζ) / (n₂ * Real.cos θi + n₁ * ζ) := by
      rw [eq_div_iff hden]
      linear_combination ζ * h2 - (n₂ : ℂ) * h1
    have ht : t = 2 * n₁ * Real.cos θi / (n₂ * Real.cos θi + n₁ * ζ) := by
      rw [eq_div_iff hden]
      linear_combination -((n₁ : ℂ) * h1 + (Real.cos θi : ℂ) * h2)
    exact ⟨hr, ht⟩
  · rintro ⟨hr, ht⟩
    subst hr ht
    have hinv := mul_inv_cancel₀ hden
    constructor
    · rw [div_eq_mul_inv, div_eq_mul_inv]
      linear_combination (-(Real.cos θi : ℂ)) * hinv
    · rw [div_eq_mul_inv]
      linear_combination (-(n₁ : ℂ)) * hinv

/-- Beyond the critical angle, `ζ = tirCosine` and `σ = n₁ sin θᵢ / n₂` satisfy
`ζ² + σ² = 1` (complex Snell cosine) and `Im ζ > 0` (the transmitted wave decays into medium 2). -/
theorem tirCosine_spec {n₁ n₂ θi : ℝ} (hn₂ : 0 < n₂) (hTIR : n₂ < n₁ * Real.sin θi) :
    tirCosine n₁ n₂ θi ^ 2 + ((n₁ * Real.sin θi / n₂ : ℝ) : ℂ) ^ 2 = 1 ∧
      0 < (tirCosine n₁ n₂ θi).im := by
  have hσ : 1 < n₁ * Real.sin θi / n₂ := by rw [one_lt_div hn₂]; exact hTIR
  have hpos : 0 < (n₁ * Real.sin θi / n₂) ^ 2 - 1 := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [tirCosine, mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt hpos.le]
    push_cast; ring
  · simp [tirCosine, Real.sqrt_pos.mpr hpos]

private lemma norm_conj_ratio (a b : ℝ) (ha : 0 < a) :
    ‖((a : ℂ) - b * I) / ((a : ℂ) + b * I)‖ = 1 := by
  have hden : ((a : ℂ) + b * I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  have hconj : (a : ℂ) - b * I = (starRingEnd ℂ) ((a : ℂ) + b * I) := by
    simp [map_add, conj_ofReal]; ring
  rw [norm_div, hconj, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hden)]

/-- **Unit modulus with an imaginary transmitted cosine.** For `cos θᵢ > 0` and positive indices,
`|r_s| = |r_p| = 1` whenever the transmitted cosine is purely imaginary, `ζ = iκ` with `κ` real:
the numerator is the complex conjugate of the denominator. Beyond the critical angle the
transmitted cosine is of this form (`tirCosine_spec`). -/
theorem tir_norm_eq_one {n₁ n₂ θi : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hci : 0 < Real.cos θi) (κ : ℝ) :
    ‖fresnelRsC n₁ n₂ θi (I * κ)‖ = 1 ∧ ‖fresnelRpC n₁ n₂ θi (I * κ)‖ = 1 := by
  constructor
  · have := norm_conj_ratio (n₁ * Real.cos θi) (n₂ * κ) (by positivity)
    rw [fresnelRsC]
    convert this using 3 <;> push_cast <;> ring
  · have := norm_conj_ratio (n₂ * Real.cos θi) (n₁ * κ) (by positivity)
    rw [fresnelRpC]
    convert this using 3 <;> push_cast <;> ring

/-- **Total internal reflection from the boundary conditions.** For `cos θᵢ > 0` and
`n₂ < n₁ sin θᵢ`, every solution of the s- or p-polarized interface conditions with the
phase-matched evanescent transmitted wave (`σ = n₁ sin θᵢ/n₂`, `ζ = tirCosine`) reflects with
`|r| = 1`. -/
theorem total_internal_reflection {n₁ n₂ θi : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hci : 0 < Real.cos θi) (hTIR : n₂ < n₁ * Real.sin θi) (r t : ℂ) :
    (SPolarizedC n₁ n₂ θi (n₁ * Real.sin θi / n₂) (tirCosine n₁ n₂ θi) r t → ‖r‖ = 1) ∧
      (PPolarizedC n₁ n₂ θi (n₁ * Real.sin θi / n₂) (tirCosine n₁ n₂ θi) r t → ‖r‖ = 1) := by
  obtain ⟨hUnit, hIm⟩ := tirCosine_spec hn₂ hTIR
  obtain ⟨hs, hp⟩ := tir_norm_eq_one hn₁ hn₂ hci (√((n₁ * Real.sin θi / n₂) ^ 2 - 1))
  have hdenS : (n₁ * Real.cos θi : ℂ) + n₂ * tirCosine n₁ n₂ θi ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [tirCosine, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re, zero_mul, mul_zero, sub_zero, add_zero] at this
    linarith [mul_pos hn₁ hci]
  have hdenP : (n₂ * Real.cos θi : ℂ) + n₁ * tirCosine n₁ n₂ θi ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [tirCosine, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re, zero_mul, mul_zero, sub_zero, add_zero] at this
    linarith [mul_pos hn₂ hci]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [((sPolarizedC_iff hdenS).mp h).1, tirCosine]; exact hs
  · rw [((pPolarizedC_iff hdenP hUnit).mp h).1, tirCosine]; exact hp

end Coelestis.Electromagnetism
