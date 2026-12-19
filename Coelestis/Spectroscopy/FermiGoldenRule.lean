import LeanCondensedMatter.QuantumTheory.LinearResponse.Perturbation.StaticTransition
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals


/-!
# SP-05 · Fermi golden rule (proof)

Proofs of the statements in `CoelestisStatements/Spectroscopy/FermiGoldenRule.lean`, under the
same names. Catalogue id SP-05.

**Proof sketch.**
* The amplitude is `-(i/ħ) V T(ω,t)` with LeanCondensedMatter's phase integral
  `T(ω,t) = ∫₀ᵗ e^{iωs} ds` (`OscillatoryIntegral.timeIntegral`); its closed forms
  `|T|² = 4 sin²(ωt/2)/ω²` (ω ≠ 0) and `T(0,t) = t` give SP-05.2 and SP-05.3, and the vendored
  Dyson computation `staticTransitionFirstVariation_eq_timeIntegral` gives SP-05.1.
* `∫ sinc² = π` (SP-05.4) by Fourier inversion: the triangle `Λ(x) = max(0, 1 − |x|)` is
  continuous and integrable, its Fourier transform (Mathlib convention `e^{-2πixξ}`) is
  computed with an explicit primitive on `[-1,0]` and `[0,1]` to be `sin²(πξ)/(πξ)²` for
  `ξ ≠ 0`, which is integrable (bounded by `2/(1+(πξ)²)`); Mathlib's inversion theorem at
  `0` gives `∫ sin²(πξ)/(πξ)² dξ = Λ(0) = 1`, and rescaling gives `π`. Rescaling again gives
  SP-05.5.
* SP-05.5 at `t = 1` is exactly the unit-mass hypothesis of LeanCondensedMatter's conditional
  theorem `OscillatoryIntegral.tendsto_scaled_spectralProfile_of_mass` (an application of
  Mathlib's peak-function theorem). With the scaling `|T(ω,t)|² = t² |T(tω,1)|²`,
  `(1/t)|c|² ρ` is `(2π/ħ²)·t·profile(tω)·|V|²ρ`, which gives SP-05.6; the change of
  variables `E = ħω` gives SP-05.7.
-/

open MeasureTheory Real Filter
open scoped Topology

namespace Coelestis.Spectroscopy

/-- First-order (Dirac) amplitude `c_f(t) = (1/(iħ)) ∫₀ᵗ V_fi e^{iω s} ds` for a constant matrix
element `V_fi = V` and Bohr frequency `ω = (E_f − E_i)/ħ`. -/
noncomputable def firstOrderAmplitude (hbar : ℝ) (V : ℂ) (ω t : ℝ) : ℂ :=
  (1 / (Complex.I * hbar)) * ∫ s in (0 : ℝ)..t, V * Complex.exp (Complex.I * ((ω * s : ℝ) : ℂ))

lemma firstOrderAmplitude_eq_timeIntegral (hbar : ℝ) (V : ℂ) (ω t : ℝ) :
    firstOrderAmplitude hbar V ω t =
      (-(Complex.I / (hbar : ℂ))) * OscillatoryIntegral.timeIntegral ω t * V := by
  unfold firstOrderAmplitude OscillatoryIntegral.timeIntegral
  rw [intervalIntegral.integral_const_mul]
  have : (1 / (Complex.I * hbar)) = -(Complex.I / (hbar : ℂ)) := by
    rcases eq_or_ne (hbar : ℂ) 0 with h | h
    · simp [h]
    · field_simp; rw [Complex.I_sq]; ring
  rw [this]; ring

lemma normSq_firstOrderAmplitude (hbar : ℝ) (V : ℂ) (ω t : ℝ) :
    ‖firstOrderAmplitude hbar V ω t‖ ^ 2 =
      ‖V‖ ^ 2 / hbar ^ 2 * ‖OscillatoryIntegral.timeIntegral ω t‖ ^ 2 := by
  rw [firstOrderAmplitude_eq_timeIntegral]
  simp only [norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, div_pow, one_pow, sq_abs]
  ring

/-- **SP-05.1 · The first Dyson term is the first-order amplitude.** For a bounded self-adjoint
`H₀` with eigenvectors `H₀|i⟩ = E_i|i⟩`, `H₀|f⟩ = E_f|f⟩` and a bounded constant perturbation `V`,
the matrix element `⟨f|K_V(t)|i⟩` of the first variation `K_V(t) = -(i/ħ) ∫₀ᵗ V_I(s) ds` of the
interaction-picture propagator equals `c_f(t)` with `V_fi = ⟨f|V|i⟩` and `ω = (E_f − E_i)/ħ`. -/
theorem dysonFirstVariation_eq_firstOrderAmplitude
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (system : QuantumTheory.LinearResponse.BoundedFreeSystem H)
    (initial final : H) (Ei Ef : ℝ)
    (hinitial : system.hamiltonian.1 initial = (Ei : ℂ) • initial)
    (hfinal : system.hamiltonian.1 final = (Ef : ℂ) • final)
    (V : H →L[ℂ] H) (t : ℝ) :
    inner ℂ final
        (QuantumTheory.LinearResponse.timeDependentPropagatorFirstVariation
          (QuantumTheory.LinearResponse.freePropagatorGroup system) system.hbar
          (fun _ => V) t initial) =
      firstOrderAmplitude system.hbar (inner ℂ final (V initial)) ((Ef - Ei) / system.hbar) t := by
  rw [QuantumTheory.LinearResponse.staticTransitionFirstVariation_eq_timeIntegral system
    initial final Ei Ef hinitial hfinal V t, firstOrderAmplitude_eq_timeIntegral]

/-- **SP-05.2 · First-order transition probability off resonance.**
`|c_f(t)|² = |V_fi|² · 4 sin²(ωt/2) / (ħ² ω²)` for `ω ≠ 0`. -/
theorem normSq_firstOrderAmplitude_of_ne (hbar : ℝ) (V : ℂ) {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    ‖firstOrderAmplitude hbar V ω t‖ ^ 2 =
      ‖V‖ ^ 2 * (4 * Real.sin (ω * t / 2) ^ 2) / (hbar ^ 2 * ω ^ 2) := by
  rw [normSq_firstOrderAmplitude, OscillatoryIntegral.norm_timeIntegral_sq _ _ hω]
  rcases eq_or_ne hbar 0 with h | h
  · simp [h]
  · field_simp

/-- **SP-05.3 · First-order transition probability at resonance.**
`|c_f(t)|² = |V_fi|² t² / ħ²` for `ω = 0` (the `ω → 0` value of SP-05.2). -/
theorem normSq_firstOrderAmplitude_resonant (hbar : ℝ) (V : ℂ) (t : ℝ) :
    ‖firstOrderAmplitude hbar V 0 t‖ ^ 2 = ‖V‖ ^ 2 * t ^ 2 / hbar ^ 2 := by
  rw [normSq_firstOrderAmplitude, OscillatoryIntegral.timeIntegral_zero]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring


open scoped FourierTransform

/-- The triangle function `Λ(x) = max(0, 1 − |x|)`, whose Fourier transform is `sinc²`. -/
private noncomputable def triangle (x : ℝ) : ℂ := ((max 0 (1 - |x|) : ℝ) : ℂ)

private lemma continuous_triangle : Continuous triangle := by unfold triangle; fun_prop

private lemma triangle_eq_zero {x : ℝ} (hx : x ∉ Set.Icc (-1:ℝ) 1) : triangle x = 0 := by
  have : 1 ≤ |x| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  simp [triangle, max_eq_left (by linarith : 1 - |x| ≤ 0)]

private lemma integrable_triangle : Integrable triangle :=
  continuous_triangle.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc fun _ hx => triangle_eq_zero hx)

private lemma hasDerivAt_primitive_one_sub (a : ℂ) (ha : a ≠ 0) (z : ℂ) :
    HasDerivAt (fun z : ℂ => (1 - z) * Complex.exp (a * z) / a + Complex.exp (a * z) / a ^ 2)
      (Complex.exp (a * z) * (1 - z)) z := by
  have h1 : HasDerivAt (fun z : ℂ => Complex.exp (a * z)) (Complex.exp (a * z) * a) z := by
    simpa using ((hasDerivAt_id z).const_mul a).cexp
  have h2 := (((hasDerivAt_id z).const_sub 1).mul h1).div_const a
  have h3 := h1.div_const (a ^ 2)
  exact (h2.add h3).congr_deriv (by simp only [id]; field_simp; ring)

private lemma hasDerivAt_primitive_one_add (a : ℂ) (ha : a ≠ 0) (z : ℂ) :
    HasDerivAt (fun z : ℂ => (1 + z) * Complex.exp (a * z) / a - Complex.exp (a * z) / a ^ 2)
      (Complex.exp (a * z) * (1 + z)) z := by
  have h1 : HasDerivAt (fun z : ℂ => Complex.exp (a * z)) (Complex.exp (a * z) * a) z := by
    simpa using ((hasDerivAt_id z).const_mul a).cexp
  have h2 := (((hasDerivAt_id z).const_add 1).mul h1).div_const a
  have h3 := h1.div_const (a ^ 2)
  exact (h2.sub h3).congr_deriv (by simp only [id]; field_simp; ring)

private lemma integral_exp_mul_one_sub (a : ℂ) (ha : a ≠ 0) :
    ∫ v in (0:ℝ)..1, Complex.exp (a * v) * (1 - v) = Complex.exp a / a ^ 2 - 1 / a - 1 / a ^ 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => (1 - (x:ℂ)) * Complex.exp (a * x) / a + Complex.exp (a * x) / a ^ 2)]
  · simp; ring
  · intro x _; exact (hasDerivAt_primitive_one_sub a ha x).comp_ofReal
  · exact (by fun_prop : Continuous fun v : ℝ => Complex.exp (a * v) * (1 - v)).intervalIntegrable _ _

private lemma integral_exp_mul_one_add (a : ℂ) (ha : a ≠ 0) :
    ∫ v in (-1:ℝ)..0, Complex.exp (a * v) * (1 + v) =
      1 / a - 1 / a ^ 2 + Complex.exp (-a) / a ^ 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => (1 + (x:ℂ)) * Complex.exp (a * x) / a - Complex.exp (a * x) / a ^ 2)]
  · simp
  · intro x _; exact (hasDerivAt_primitive_one_add a ha x).comp_ofReal
  · exact (by fun_prop : Continuous fun v : ℝ => Complex.exp (a * v) * (1 + v)).intervalIntegrable _ _

private lemma triangle_of_nonpos {v : ℝ} (h1 : -1 ≤ v) (h0 : v ≤ 0) : triangle v = 1 + v := by
  simp only [triangle, abs_of_nonpos h0]
  rw [max_eq_right (by linarith)]; push_cast; ring

private lemma triangle_of_nonneg {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : triangle v = 1 - v := by
  simp only [triangle, abs_of_nonneg h0]
  rw [max_eq_right (by linarith)]; push_cast; ring

lemma fourier_triangle {ξ : ℝ} (hξ : ξ ≠ 0) :
    𝓕 triangle ξ = (((sin (π * ξ) / (π * ξ)) ^ 2 : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  set a : ℂ := ((-2 * π * ξ : ℝ) : ℂ) * Complex.I with ha_def
  have ha : a ≠ 0 := by
    refine mul_ne_zero ?_ Complex.I_ne_zero
    exact_mod_cast (by have := pi_pos; positivity : -2 * π * ξ ≠ 0)
  have hpt : ∀ v : ℝ, Complex.exp (↑(-2 * π * v * ξ) * Complex.I) • triangle v =
      Complex.exp (a * v) * triangle v := by
    intro v; rw [smul_eq_mul, ha_def]; congr 2; push_cast; ring
  simp_rw [hpt]
  have hcont : Continuous fun v : ℝ => Complex.exp (a * v) * triangle v := by
    have := continuous_triangle; fun_prop
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-1:ℝ) 1)
    (fun x hx => by simp [triangle_eq_zero hx]),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_congr (g := fun v : ℝ => Complex.exp (a * v) * (1 + v))
      (fun v hv => by
        rw [Set.uIcc_of_le (by norm_num)] at hv
        simp only [triangle_of_nonpos hv.1 hv.2]),
    intervalIntegral.integral_congr (a := 0) (b := 1)
      (g := fun v : ℝ => Complex.exp (a * v) * (1 - v))
      (fun v hv => by
        rw [Set.uIcc_of_le (by norm_num)] at hv
        simp only [triangle_of_nonneg hv.1 hv.2]),
    integral_exp_mul_one_add a ha, integral_exp_mul_one_sub a ha]
  have hcos : Complex.exp a + Complex.exp (-a) = 2 * ((cos (2 * π * ξ) : ℝ) : ℂ) := by
    rw [ha_def, Complex.ofReal_cos, ← neg_mul, Complex.two_cos]
    push_cast
    rw [add_comm]; congr 2 <;> ring
  have hsq : a ^ 2 = -(((2 * π * ξ) ^ 2 : ℝ) : ℂ) := by
    rw [ha_def]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hcos2 : cos (2 * π * ξ) = 1 - 2 * sin (π * ξ) ^ 2 := by
    rw [show 2 * π * ξ = 2 * (π * ξ) by ring, cos_two_mul, sin_sq]; ring
  have hpx : (π * ξ) ≠ 0 := by have := pi_pos; positivity
  calc
    _ = (Complex.exp a + Complex.exp (-a) - 2) / a ^ 2 := by field_simp; ring
    _ = _ := by
      rw [hcos, hsq, hcos2]
      have hpx' : ((π * ξ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpx
      push_cast
      field_simp
      ring

private lemma sinc_sq_le_two_mul_inv (x : ℝ) : sinc x ^ 2 ≤ 2 * (1 + x ^ 2)⁻¹ := by
  rcases le_or_gt (x ^ 2) 1 with hx | hx
  · have h1 : sinc x ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one x)
    have h2 : 1 ≤ 2 * (1 + x ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
    linarith
  · have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
    rw [sinc_of_ne_zero hx0, div_pow, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sin_sq_le_one x]

lemma integrable_sinc_sq : Integrable (fun x : ℝ => sinc x ^ 2) := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono'
    ((continuous_sinc.pow 2).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sinc_sq_le_two_mul_inv x

/-- **SP-05.4 · Integral of sinc squared.** `∫_ℝ (sin x / x)² dx = π`. -/
theorem integral_sinc_sq : ∫ x : ℝ, sinc x ^ 2 = π := by
  set g : ℝ → ℂ := fun ξ => ((sinc (π * ξ) ^ 2 : ℝ) : ℂ) with hg
  have hgi : Integrable g := (integrable_sinc_sq.comp_mul_left' pi_ne_zero).ofReal
  have hae : 𝓕 triangle =ᵐ[volume] g := by
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with ξ hξ
    rw [fourier_triangle hξ, hg]; dsimp only; rw [sinc_of_ne_zero (by have := pi_pos; positivity)]
  have hFi : Integrable (𝓕 triangle) := hgi.congr hae.symm
  have hinv := integrable_triangle.fourierInv_fourier_eq hFi (v := 0) continuous_triangle.continuousAt
  rw [fourierInv_eq] at hinv
  simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul] at hinv
  rw [integral_congr_ae hae, hg] at hinv
  dsimp only at hinv
  rw [integral_complex_ofReal] at hinv
  have h1 : ∫ ξ : ℝ, sinc (π * ξ) ^ 2 = 1 := by
    have : triangle 0 = 1 := by simp [triangle]
    rw [this] at hinv; exact_mod_cast hinv
  rw [Measure.integral_comp_mul_left (fun x => sinc x ^ 2) π, smul_eq_mul,
    abs_of_pos (inv_pos.2 pi_pos)] at h1
  field_simp at h1
  linarith

/-- **SP-05.5 · Total weight of the golden-rule kernel.**
`∫_ℝ sin²(ωt/2)/ω² dω = π|t|/2` for every real `t`. -/
theorem integral_sin_sq_div_sq (t : ℝ) :
    ∫ ω : ℝ, Real.sin (ω * t / 2) ^ 2 / ω ^ 2 = π * |t| / 2 := by
  rcases eq_or_ne t 0 with ht | ht
  · simp [ht]
  have hae : (fun ω : ℝ => Real.sin (ω * t / 2) ^ 2 / ω ^ 2) =ᵐ[volume]
      fun ω => (t / 2) ^ 2 * sinc (t / 2 * ω) ^ 2 := by
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with ω hω
    rw [sinc_of_ne_zero (by positivity)]
    field_simp
  rw [integral_congr_ae hae, integral_const_mul,
    Measure.integral_comp_mul_left (fun x => sinc x ^ 2) (t / 2), integral_sinc_sq, smul_eq_mul,
    abs_inv, abs_div, abs_two]
  have : |t| ≠ 0 := abs_ne_zero.2 ht
  rw [div_pow, ← sq_abs t]
  field_simp

lemma integral_spectralProfile : ∫ ω : ℝ, OscillatoryIntegral.spectralProfile ω = 1 := by
  have hae : (fun ω : ℝ => OscillatoryIntegral.spectralProfile ω) =ᵐ[volume]
      fun ω => (2 / π) * (Real.sin (ω * 1 / 2) ^ 2 / ω ^ 2) := by
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with ω hω
    rw [OscillatoryIntegral.spectralProfile, OscillatoryIntegral.norm_timeIntegral_sq _ _ hω]
    field_simp
    ring
  rw [integral_congr_ae hae, integral_const_mul, integral_sin_sq_div_sq]
  field_simp
  simp

lemma normSq_timeIntegral_scale (ω t : ℝ) :
    ‖OscillatoryIntegral.timeIntegral ω t‖ ^ 2 =
      t ^ 2 * ‖OscillatoryIntegral.timeIntegral (t * ω) 1‖ ^ 2 := by
  rcases eq_or_ne t 0 with ht | ht
  · simp [ht, OscillatoryIntegral.timeIntegral]
  rcases eq_or_ne ω 0 with hω | hω
  · simp [hω, OscillatoryIntegral.timeIntegral_zero]
  rw [OscillatoryIntegral.norm_timeIntegral_sq _ _ hω,
    OscillatoryIntegral.norm_timeIntegral_sq _ _ (mul_ne_zero ht hω)]
  field_simp

/-- **SP-05.6 · Golden-rule rate, frequency form.** For final states labelled by the Bohr
 frequency `ω`, with density `ρ(ω)` per unit angular frequency and matrix elements `V(ω)`, such
 that `|V|² ρ` is integrable, `ρ` is non-negative, and `V`, `ρ` are continuous at `0`,
`(1/t) ∫ |c(ω,t)|² ρ(ω) dω → 2π |V(0)|² ρ(0) / ħ²` as `t → ∞`. -/
theorem tendsto_transitionRate_frequency {hbar : ℝ} (hhbar : 0 < hbar)
    (V : ℝ → ℂ) (ρ : ℝ → ℝ)
    (hInt : Integrable (fun ω => ‖V ω‖ ^ 2 * ρ ω))
    (hV : ContinuousAt V 0) (hρ : ContinuousAt ρ 0)
    (hρ_nonneg : ∀ ω, 0 ≤ ρ ω) :
    Tendsto (fun t : ℝ => (1 / t) * ∫ ω : ℝ, ‖firstOrderAmplitude hbar (V ω) ω t‖ ^ 2 * ρ ω)
      atTop (𝓝 (2 * π * ‖V 0‖ ^ 2 * ρ 0 / hbar ^ 2)) := by
  set w : ℝ → ℝ := fun ω => ‖V ω‖ ^ 2 * ρ ω with hw
  have hwc : ContinuousAt w 0 := (hV.norm.pow 2).mul hρ
  have h := OscillatoryIntegral.tendsto_scaled_spectralProfile_of_mass
    integral_spectralProfile w hInt hwc
  have h2 := h.const_mul (2 * π / hbar ^ 2)
  rw [show 2 * π / hbar ^ 2 * w 0 = 2 * π * ‖V 0‖ ^ 2 * ρ 0 / hbar ^ 2 by
    rw [hw]; ring] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← integral_const_mul, ← integral_const_mul]
  congr 1
  funext ω
  rw [normSq_firstOrderAmplitude, normSq_timeIntegral_scale, OscillatoryIntegral.spectralProfile,
    hw]
  field_simp

/-- **SP-05.7 · Fermi golden rule.** For final states labelled by `E = E_f − E_i`, with density
 of states `ρ(E)` per unit energy and matrix elements `V(E)`, such that `|V|² ρ` is integrable,
 `ρ` is non-negative, and `V`, `ρ` are continuous on the energy shell `E = 0`, the first-order transition rate
`(1/t) ∫ |c(E/ħ, t)|² ρ(E) dE` tends to `(2π/ħ) |V(0)|² ρ(0)` as `t → ∞`. -/
theorem fermi_golden_rule {hbar : ℝ} (hhbar : 0 < hbar)
    (V : ℝ → ℂ) (ρ : ℝ → ℝ)
    (hInt : Integrable (fun E => ‖V E‖ ^ 2 * ρ E))
    (hV : ContinuousAt V 0) (hρ : ContinuousAt ρ 0)
    (hρ_nonneg : ∀ E, 0 ≤ ρ E) :
    Tendsto
      (fun t : ℝ => (1 / t) * ∫ E : ℝ, ‖firstOrderAmplitude hbar (V E) (E / hbar) t‖ ^ 2 * ρ E)
      atTop (𝓝 (2 * π / hbar * ‖V 0‖ ^ 2 * ρ 0)) := by
  have hne : hbar ≠ 0 := hhbar.ne'
  have hInt' : Integrable (fun ω => ‖V (hbar * ω)‖ ^ 2 * ρ (hbar * ω)) :=
    hInt.comp_mul_left' hne
  have hcm : ContinuousAt (fun ω : ℝ => hbar * ω) 0 := (continuous_const.mul continuous_id).continuousAt
  have hV' : ContinuousAt (fun ω => V (hbar * ω)) 0 := by
    have := hV; rw [← mul_zero hbar] at this; exact this.comp hcm
  have hρ' : ContinuousAt (fun ω => ρ (hbar * ω)) 0 := by
    have := hρ; rw [← mul_zero hbar] at this; exact this.comp hcm
  have h := (tendsto_transitionRate_frequency hhbar (fun ω => V (hbar * ω))
    (fun ω => ρ (hbar * ω)) hInt' hV' hρ'
    (fun ω => hρ_nonneg (hbar * ω))).const_mul hbar
  simp only [mul_zero] at h
  rw [show hbar * (2 * π * ‖V 0‖ ^ 2 * ρ 0 / hbar ^ 2) = 2 * π / hbar * ‖V 0‖ ^ 2 * ρ 0 by
    field_simp] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  have hsub := Measure.integral_comp_div
    (fun ω : ℝ => ‖firstOrderAmplitude hbar (V (hbar * ω)) ω t‖ ^ 2 * ρ (hbar * ω)) hbar
  simp only [mul_div_cancel₀ _ hne, smul_eq_mul, abs_of_pos hhbar] at hsub
  show _ = 1 / t * _
  rw [hsub]
  ring

end Coelestis.Spectroscopy
