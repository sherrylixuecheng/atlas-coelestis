import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Stoodfast.Fields.Optics.Interference
import Coelestis.Electromagnetism.Fresnel

/-!
# EL-23 · Fabry–Pérot transmission: the Airy function of a lossless etalon (proofs)

Proofs of the statements in `CoelestisStatements/Electromagnetism/FabryPerot.lean`; see that file
for the physics, the setting and what is not covered.

**Proof sketch.** The transmitted partial waves `τ qⁿ` with round-trip factor `q = ρ² e^{iδ}` form a
geometric series with `‖q‖ = ‖ρ‖² < 1`, so they sum to `τ/(1 − q)` (Mathlib
`hasSum_geometric_of_norm_lt_one`). Writing `ρ = ‖ρ‖ e^{i arg ρ}` gives `q = R e^{iψ}` with
`ψ = δ + 2 arg ρ`, and `|1 − R e^{iψ}|² = 1 − 2R cos ψ + R² = (1 − R)² + 4R sin²(ψ/2)`; dividing
`|τ|² = (1 − R)²` by it gives Stoodfast's `airy R ψ`. The Stokes relations for the Fresnel
coefficients of EL-04 are field identities. Peak, valley and half-maximum statements reduce to
`1/(1 + x)` with `x = F sin²(ψ/2) ≥ 0`; the half-width uses monotonicity of `sin` on
`[−π/2, π/2]` (`Real.lt_arcsin_iff_sin_lt`). The ratio of the exact finesse to its approximation is
`u/arcsin u`, with `u = 1/√F = (1 − R)/(2√R)`. As `R → 1⁻`, `u → 0` and the ratio tends to one
by `arcsin' 0 = 1` (`Real.hasDerivAt_arcsin`, `hasDerivAt_iff_tendsto_slope`). Catalogue id EL-23.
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
  have hq : ‖roundTrip ρ δ‖ < 1 := by
    rw [roundTrip, norm_mul, norm_pow, norm_exp_ofReal_mul_I, mul_one]
    nlinarith [norm_nonneg ρ]
  have h := (hasSum_geometric_of_norm_lt_one hq).mul_left τ
  unfold etalonPartialWave etalonAmplitude
  rw [div_eq_mul_inv]
  convert h using 1

/-- For effective phase `ψ`, the Airy function is `1/(1 + F sin²(ψ/2))` with coefficient of finesse `F`. -/
theorem airy_eq_coefficientOfFinesse (R δ : ℝ) :
    airy R δ = 1 / (1 + coefficientOfFinesse R * Real.sin (δ / 2) ^ 2) := rfl

/-- `|1 − ρ² e^{iδ}|² = (1 − R)² + 4R sin²((δ + 2 arg ρ)/2)` for `|ρ|² = R`. -/
theorem normSq_one_sub_roundTrip {ρ : ℂ} {R : ℝ} (hρ : Complex.normSq ρ = R) (δ : ℝ) :
    Complex.normSq (1 - roundTrip ρ δ) =
      (1 - R) ^ 2 + 4 * R * Real.sin ((δ + 2 * Complex.arg ρ) / 2) ^ 2 := by
  set ψ := δ + 2 * Complex.arg ρ with hψ
  have hq : roundTrip ρ δ = (R : ℂ) * Complex.exp (ψ * I) := by
    have hpol := norm_mul_exp_arg_mul_I ρ
    rw [roundTrip, ← hρ, ← Complex.sq_norm]
    conv_lhs => rw [← hpol]
    rw [mul_pow, ← Complex.exp_natCast_mul, mul_assoc, ← Complex.exp_add, hψ]
    push_cast
    ring_nf
  rw [hq, Complex.normSq_apply]
  have hre : (1 - (R : ℂ) * Complex.exp (ψ * I)).re = 1 - R * Real.cos ψ := by
    simp [Complex.exp_ofReal_mul_I_re]
  have him : (1 - (R : ℂ) * Complex.exp (ψ * I)).im = -(R * Real.sin ψ) := by
    simp [Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  have h2 : ψ = 2 * (ψ / 2) := by ring
  rw [h2, Real.cos_two_mul, Real.sin_two_mul, ← h2]
  have hsc := Real.sin_sq_add_cos_sq (ψ / 2)
  linear_combination (4 * R ^ 2 * Real.cos (ψ / 2) ^ 2 - 4 * R) * hsc

/-- **Airy transmission of a lossless etalon.** For identical lossless mirrors with internal
amplitude reflection `ρ`, `|ρ|² = R < 1`, and transmission product `τ` with `|τ|² = (1 − R)²`, the
transmittance `|τ/(1 − ρ² e^{iδ})|²` is the Airy function of the total round-trip phase
`δ + 2 arg ρ`. -/
theorem etalon_transmittance {τ ρ : ℂ} {R : ℝ} (hR1 : R < 1) (hρ : Complex.normSq ρ = R)
    (hτ : Complex.normSq τ = (1 - R) ^ 2) (δ : ℝ) :
    Complex.normSq (etalonAmplitude τ ρ δ) = airy R (δ + 2 * Complex.arg ρ) := by
  have hR0 : 0 ≤ R := hρ ▸ Complex.normSq_nonneg ρ
  rw [etalonAmplitude, Complex.normSq_div, normSq_one_sub_roundTrip hρ, hτ, airy]
  have h1 : (1 - R) ^ 2 ≠ 0 := by have : 0 < 1 - R := by linarith
                                  positivity
  field_simp

/-- **Free spectral range.** The Airy function is `2π`-periodic in the effective round-trip phase. -/
theorem airy_add_two_pi (R δ : ℝ) : airy R (δ + 2 * Real.pi) = airy R δ := by
  have h : (δ + 2 * Real.pi) / 2 = δ / 2 + Real.pi := by ring
  rw [airy, airy, h, Real.sin_add_pi, neg_sq]

/-- **Stokes relations for the s-polarized Fresnel coefficients (EL-04).** Going back across the
interface reverses the sign of the reflection coefficient, `r_s' = −r_s`, and the product of the two
transmission coefficients is `t_s t_s' = 1 − r_s²`. -/
theorem fresnel_stokes_s {n₁ n₂ θi θt : ℝ}
    (hden : n₁ * Real.cos θi + n₂ * Real.cos θt ≠ 0) :
    fresnelRs n₂ n₁ θt θi = -fresnelRs n₁ n₂ θi θt ∧
      fresnelTs n₁ n₂ θi θt * fresnelTs n₂ n₁ θt θi = 1 - fresnelRs n₁ n₂ θi θt ^ 2 := by
  unfold fresnelRs fresnelTs
  rw [show n₂ * Real.cos θt + n₁ * Real.cos θi = n₁ * Real.cos θi + n₂ * Real.cos θt by ring]
  constructor
  · field_simp
    ring
  · rw [div_mul_div_comm, div_pow, one_sub_div (pow_ne_zero 2 hden)]
    ring

/-- **Stokes relations for the p-polarized Fresnel coefficients (EL-04).** `r_p' = −r_p` and
`t_p t_p' = 1 − r_p²`. -/
theorem fresnel_stokes_p {n₁ n₂ θi θt : ℝ}
    (hden : n₂ * Real.cos θi + n₁ * Real.cos θt ≠ 0) :
    fresnelRp n₂ n₁ θt θi = -fresnelRp n₁ n₂ θi θt ∧
      fresnelTp n₁ n₂ θi θt * fresnelTp n₂ n₁ θt θi = 1 - fresnelRp n₁ n₂ θi θt ^ 2 := by
  unfold fresnelRp fresnelTp
  rw [show n₁ * Real.cos θt + n₂ * Real.cos θi = n₂ * Real.cos θi + n₁ * Real.cos θt by ring]
  constructor
  · field_simp
    ring
  · rw [div_mul_div_comm, div_pow, one_sub_div (pow_ne_zero 2 hden)]
    ring

/-- For a real internal reflection amplitude the reflection phase drops out of the Airy function. -/
private lemma etalon_transmittance_ofReal {τ : ℂ} {r : ℝ} (hr : r ^ 2 < 1)
    (hτ : Complex.normSq τ = (1 - r ^ 2) ^ 2) (δ : ℝ) :
    Complex.normSq (etalonAmplitude τ (r : ℂ) δ) = airy (r ^ 2) δ := by
  have hρ : Complex.normSq (r : ℂ) = r ^ 2 := by rw [Complex.normSq_ofReal]; ring
  rw [etalon_transmittance hr hρ hτ δ]
  rcases le_or_gt 0 r with h | h
  · rw [Complex.arg_ofReal_of_nonneg h, mul_zero, add_zero]
  · rw [Complex.arg_ofReal_of_neg h]
    exact airy_add_two_pi _ _

private lemma sq_div_lt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((a - b) / (a + b)) ^ 2 < 1 := by
  rw [div_pow, div_lt_one (by positivity)]
  nlinarith [mul_pos ha hb]

/-- **Uncoated dielectric etalon, s polarization.** A plane-parallel slab of index `n₂` in a medium
of index `n₁` (angles `θi` outside, `θt` inside, both cosines positive): with the EL-04 Fresnel
coefficients, internal reflection `r_s' = r_s(n₂ → n₁)` and transmission product
`t_s(n₁ → n₂) t_s(n₂ → n₁)`, the transmittance is the Airy function with `R = r_s²`. -/
theorem slab_transmittance_s {n₁ n₂ θi θt : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hci : 0 < Real.cos θi) (hct : 0 < Real.cos θt) (δ : ℝ) :
    Complex.normSq (etalonAmplitude
        ((fresnelTs n₁ n₂ θi θt * fresnelTs n₂ n₁ θt θi : ℝ) : ℂ) (fresnelRs n₂ n₁ θt θi : ℂ) δ) =
      airy (fresnelRs n₁ n₂ θi θt ^ 2) δ := by
  have ha : 0 < n₁ * Real.cos θi := mul_pos hn₁ hci
  have hb : 0 < n₂ * Real.cos θt := mul_pos hn₂ hct
  obtain ⟨hr, ht⟩ := fresnel_stokes_s (n₁ := n₁) (n₂ := n₂) (θi := θi) (θt := θt) (by positivity)
  have hlt : fresnelRs n₁ n₂ θi θt ^ 2 < 1 := sq_div_lt_one ha hb
  have hR : fresnelRs n₂ n₁ θt θi ^ 2 = fresnelRs n₁ n₂ θi θt ^ 2 := by rw [hr, neg_sq]
  have hlt' : fresnelRs n₂ n₁ θt θi ^ 2 < 1 := by rw [hR]; exact hlt
  have hτ : Complex.normSq ((fresnelTs n₁ n₂ θi θt * fresnelTs n₂ n₁ θt θi : ℝ) : ℂ) =
      (1 - fresnelRs n₂ n₁ θt θi ^ 2) ^ 2 := by
    rw [Complex.normSq_ofReal, ht, hR]; ring
  rw [etalon_transmittance_ofReal hlt' hτ δ, hR]

/-- **Uncoated dielectric etalon, p polarization.** As `slab_transmittance_s` with the
p-polarized Fresnel coefficients; the transmittance is the Airy function with `R = r_p²`. -/
theorem slab_transmittance_p {n₁ n₂ θi θt : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hci : 0 < Real.cos θi) (hct : 0 < Real.cos θt) (δ : ℝ) :
    Complex.normSq (etalonAmplitude
        ((fresnelTp n₁ n₂ θi θt * fresnelTp n₂ n₁ θt θi : ℝ) : ℂ) (fresnelRp n₂ n₁ θt θi : ℂ) δ) =
      airy (fresnelRp n₁ n₂ θi θt ^ 2) δ := by
  have ha : 0 < n₂ * Real.cos θi := mul_pos hn₂ hci
  have hb : 0 < n₁ * Real.cos θt := mul_pos hn₁ hct
  obtain ⟨hr, ht⟩ := fresnel_stokes_p (n₁ := n₁) (n₂ := n₂) (θi := θi) (θt := θt) (by positivity)
  have hlt : fresnelRp n₁ n₂ θi θt ^ 2 < 1 := sq_div_lt_one ha hb
  have hR : fresnelRp n₂ n₁ θt θi ^ 2 = fresnelRp n₁ n₂ θi θt ^ 2 := by rw [hr, neg_sq]
  have hlt' : fresnelRp n₂ n₁ θt θi ^ 2 < 1 := by rw [hR]; exact hlt
  have hτ : Complex.normSq ((fresnelTp n₁ n₂ θi θt * fresnelTp n₂ n₁ θt θi : ℝ) : ℂ) =
      (1 - fresnelRp n₂ n₁ θt θi ^ 2) ^ 2 := by
    rw [Complex.normSq_ofReal, ht, hR]; ring
  rw [etalon_transmittance_ofReal hlt' hτ δ, hR]

private lemma coefficientOfFinesse_pos {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    0 < coefficientOfFinesse R := by
  unfold coefficientOfFinesse
  have : 0 < 1 - R := by linarith
  positivity

private lemma coefficientOfFinesse_nonneg {R : ℝ} (hR0 : 0 ≤ R) : 0 ≤ coefficientOfFinesse R := by
  unfold coefficientOfFinesse; positivity

/-- **Transmission peaks.** For `0 < R < 1` the transmittance reaches `1` exactly at the resonances
`ψ = 2πm`, `m ∈ ℤ`, in effective phase. -/
theorem airy_eq_one_iff {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (δ : ℝ) :
    airy R δ = 1 ↔ ∃ m : ℤ, δ = 2 * Real.pi * m := by
  have hF := coefficientOfFinesse_pos hR0 hR1
  rw [airy_eq_coefficientOfFinesse]
  have hx : 0 ≤ coefficientOfFinesse R * Real.sin (δ / 2) ^ 2 := by positivity
  constructor
  · intro h
    have h1 : coefficientOfFinesse R * Real.sin (δ / 2) ^ 2 = 0 := by
      rw [div_eq_one_iff_eq (by positivity)] at h
      linarith
    have h2 : Real.sin (δ / 2) = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h hF.ne'
      · exact pow_eq_zero_iff (by norm_num) |>.mp h
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h2
    exact ⟨m, by linarith⟩
  · rintro ⟨m, rfl⟩
    exact airy_resonance R m

/-- **Peak height.** For `R ≥ 0` the largest transmittance is `1`. -/
theorem airy_isGreatest {R : ℝ} (hR0 : 0 ≤ R) : IsGreatest (Set.range (airy R)) 1 := by
  refine ⟨⟨0, by simpa using airy_resonance R 0⟩, ?_⟩
  rintro _ ⟨δ, rfl⟩
  exact airy_le_one hR0 δ

/-- **Transmission minimum.** For `0 ≤ R < 1` the smallest transmittance, reached half-way between
peaks (`ψ = π` in effective phase), is `(1 − R)²/(1 + R)² = 1/(1 + F)`. -/
theorem airy_isLeast {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    IsLeast (Set.range (airy R)) ((1 - R) ^ 2 / (1 + R) ^ 2) := by
  refine ⟨⟨Real.pi, airy_antiresonance hR1.ne (by linarith)⟩, ?_⟩
  rintro _ ⟨δ, rfl⟩
  have hF := coefficientOfFinesse_nonneg hR0
  have hmin : (1 - R) ^ 2 / (1 + R) ^ 2 = 1 / (1 + coefficientOfFinesse R) := by
    unfold coefficientOfFinesse
    have : (1 - R) ^ 2 ≠ 0 := by have : 0 < 1 - R := by linarith
                                 positivity
    have : (1 + R) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [hmin, airy_eq_coefficientOfFinesse]
  apply one_div_le_one_div_of_le (by positivity)
  have := Real.sin_sq_le_one (δ / 2)
  nlinarith

/-- **Half maximum.** For `0 < R < 1`, `T(ψ) = 1/2` exactly when `sin²(ψ/2) = 1/F` in effective phase. -/
theorem airy_eq_half_iff {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (δ : ℝ) :
    airy R δ = 1 / 2 ↔ Real.sin (δ / 2) ^ 2 = 1 / coefficientOfFinesse R := by
  have hF := coefficientOfFinesse_pos hR0 hR1
  rw [airy_eq_coefficientOfFinesse]
  have hx : 0 ≤ coefficientOfFinesse R * Real.sin (δ / 2) ^ 2 := by positivity
  rw [div_eq_div_iff (by positivity) (by norm_num), eq_div_iff hF.ne']
  constructor <;> intro h <;> linarith

private lemma sin_halfWidth {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hF : 1 ≤ coefficientOfFinesse R) :
    Real.sin (halfWidth R / 2) = 1 / Real.sqrt (coefficientOfFinesse R) ∧
      1 / Real.sqrt (coefficientOfFinesse R) ∈ Icc (-1 : ℝ) 1 := by
  have hpos := coefficientOfFinesse_pos hR0 hR1
  have hs : 1 ≤ Real.sqrt (coefficientOfFinesse R) := Real.one_le_sqrt.mpr hF
  have hu : 1 / Real.sqrt (coefficientOfFinesse R) ∈ Icc (-1 : ℝ) 1 := by
    constructor
    · have : 0 ≤ 1 / Real.sqrt (coefficientOfFinesse R) := by positivity
      linarith
    · exact (div_le_one (by linarith)).mpr hs
  refine ⟨?_, hu⟩
  rw [halfWidth, mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin hu.1 hu.2]

/-- **Half-width.** When `F ≥ 1` (so that the transmittance does drop to one half), the
transmittance equals `1/2` at effective phase `ψ = ±δ½` with `δ½ = 2 arcsin(1/√F)`. -/
theorem airy_halfWidth {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hF : 1 ≤ coefficientOfFinesse R) :
    airy R (halfWidth R) = 1 / 2 ∧ airy R (-halfWidth R) = 1 / 2 := by
  have hpos := coefficientOfFinesse_pos hR0 hR1
  have hsin := (sin_halfWidth hR0 hR1 hF).1
  have hsq : Real.sin (halfWidth R / 2) ^ 2 = 1 / coefficientOfFinesse R := by
    rw [hsin, div_pow, Real.sq_sqrt hpos.le, one_pow]
  refine ⟨(airy_eq_half_iff hR0 hR1 _).mpr hsq, (airy_eq_half_iff hR0 hR1 _).mpr ?_⟩
  rw [neg_div, Real.sin_neg, neg_sq, hsq]

/-- **Full width at half maximum.** Within one free spectral range around a peak (`|ψ| ≤ π` in
effective phase), the transmittance exceeds one half exactly for `|ψ| < δ½`. The peak's full
width at half maximum is `2 δ½` for `F ≥ 1`. -/
theorem half_lt_airy_iff {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hF : 1 ≤ coefficientOfFinesse R)
    {δ : ℝ} (hδ : |δ| ≤ Real.pi) :
    1 / 2 < airy R δ ↔ |δ| < halfWidth R := by
  have hpos := coefficientOfFinesse_pos hR0 hR1
  obtain ⟨-, hu⟩ := sin_halfWidth hR0 hR1 hF
  set u := 1 / Real.sqrt (coefficientOfFinesse R) with hu_def
  have hsqrt : 0 < Real.sqrt (coefficientOfFinesse R) := Real.sqrt_pos.mpr hpos
  have hu0 : 0 < u := by positivity
  rw [airy_eq_coefficientOfFinesse]
  have hx : 0 ≤ coefficientOfFinesse R * Real.sin (δ / 2) ^ 2 := by positivity
  -- `1/2 < 1/(1+x) ↔ x < 1`
  have step1 : 1 / 2 < 1 / (1 + coefficientOfFinesse R * Real.sin (δ / 2) ^ 2) ↔
      coefficientOfFinesse R * Real.sin (δ / 2) ^ 2 < 1 := by
    rw [one_div_lt_one_div (by norm_num) (add_pos_of_pos_of_nonneg one_pos hx)]
    constructor <;> intro h <;> linarith
  -- `F s² < 1 ↔ |s| < u`
  have step2 : coefficientOfFinesse R * Real.sin (δ / 2) ^ 2 < 1 ↔ |Real.sin (δ / 2)| < u := by
    have hFu : coefficientOfFinesse R = (1 / u) ^ 2 := by
      rw [hu_def, one_div_one_div, Real.sq_sqrt hpos.le]
    rw [hFu, div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity),
      sq_lt_sq, abs_of_pos hu0]
  -- `|sin(δ/2)| = sin |δ/2|` and monotonicity of `sin` on `[−π/2, π/2]`
  have hhalf : |δ / 2| ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [abs_div, abs_two]
    constructor
    · have := abs_nonneg δ; have := Real.pi_pos; linarith
    · linarith
  have habs : |Real.sin (δ / 2)| = Real.sin |δ / 2| := by
    rcases le_or_gt 0 (δ / 2) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      apply Real.sin_nonneg_of_nonneg_of_le_pi h
      have := hhalf.2; rw [abs_of_nonneg h] at this; linarith [Real.pi_pos]
    · rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos]
      apply Real.sin_nonpos_of_nonpos_of_neg_pi_le h.le
      have := hhalf.2; rw [abs_of_neg h] at this; linarith [Real.pi_pos]
  rw [step1, step2, habs, ← Real.lt_arcsin_iff_sin_lt hhalf hu, halfWidth, abs_div, abs_two]
  constructor <;> intro h <;> linarith

/-- **The finesse in terms of `R`.** For `0 ≤ R < 1`, `𝓕 = π √F / 2 = π √R/(1 − R)`. -/
theorem finesse_eq {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    finesse R = Real.pi * Real.sqrt R / (1 - R) := by
  have h1 : 0 < 1 - R := by linarith
  have hF : coefficientOfFinesse R = (2 * Real.sqrt R / (1 - R)) ^ 2 := by
    rw [coefficientOfFinesse, div_pow, mul_pow, Real.sq_sqrt hR0]
    norm_num
  rw [finesse, hF, Real.sqrt_sq (by positivity)]
  field_simp

/-- **High-reflectance finesse asymptotic.** As `R → 1⁻` the
ratio of the exact finesse `2π/(2 δ½)` (free spectral range over full width at half maximum) to
`π √F / 2` tends to `1`. -/
theorem tendsto_exactFinesse_div_finesse :
    Tendsto (fun R => exactFinesse R / finesse R) (𝓝[<] 1) (𝓝 1) := by
  -- `arcsin u / u → 1` as `u → 0`, `u ≠ 0`
  have hslope : Tendsto (fun u : ℝ => Real.arcsin u / u) (𝓝[≠] 0) (𝓝 1) := by
    have hd := Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Real.sqrt_one, div_one] at hd
    have := hasDerivAt_iff_tendsto_slope.mp hd
    refine this.congr' (Eventually.of_forall fun u => ?_)
    simp [slope_def_field, Real.arcsin_zero]
  have hinv : Tendsto (fun u : ℝ => u / Real.arcsin u) (𝓝[≠] 0) (𝓝 1) := by
    have := hslope.inv₀ one_ne_zero
    simpa [inv_div] using this
  -- `u(R) = (1 − R)/(2√R) → 0`, `u(R) ≠ 0` for `R` near `1⁻`
  have hev : ∀ᶠ R in 𝓝[<] (1 : ℝ), R ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  have hu_eq : ∀ R ∈ Ioo (0 : ℝ) 1,
      1 / Real.sqrt (coefficientOfFinesse R) = (1 - R) / (2 * Real.sqrt R) := by
    intro R hR
    have h1 : 0 < 1 - R := by linarith [hR.2]
    rw [coefficientOfFinesse, Real.sqrt_div' _ (by positivity), Real.sqrt_sq h1.le,
      Real.sqrt_mul' _ hR.1.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR.1
    field_simp
  have hu_tend : Tendsto (fun R : ℝ => 1 / Real.sqrt (coefficientOfFinesse R)) (𝓝[<] 1)
      (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : Tendsto (fun R : ℝ => (1 - R) / (2 * Real.sqrt R)) (𝓝[<] 1) (𝓝 0) := by
        have : ContinuousAt (fun R : ℝ => (1 - R) / (2 * Real.sqrt R)) 1 := by
          fun_prop (disch := norm_num)
        simpa using this.tendsto.mono_left nhdsWithin_le_nhds
      exact hc.congr' (hev.mono fun R hR => (hu_eq R hR).symm)
    · filter_upwards [hev] with R hR
      rw [hu_eq R hR]
      have h1 : 0 < 1 - R := by linarith [hR.2]
      have : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR.1
      exact (div_pos h1 (by positivity)).ne'
  refine (hinv.comp hu_tend).congr' ?_
  filter_upwards [hev] with R hR
  have hF := coefficientOfFinesse_pos hR.1 hR.2
  have hs : 0 < Real.sqrt (coefficientOfFinesse R) := Real.sqrt_pos.mpr hF
  have harc : 0 < Real.arcsin (1 / Real.sqrt (coefficientOfFinesse R)) :=
    Real.arcsin_pos.mpr (by positivity)
  simp only [Function.comp, exactFinesse, finesse, halfWidth]
  field_simp

end Coelestis.Electromagnetism
