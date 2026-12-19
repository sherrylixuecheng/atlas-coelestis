import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# DD-06 · Thin-film Gaussian and diffusion-couple error-function solutions of Fick's second law
(proof)

Proofs of the statements in `CoelestisStatements/DefectsDiffusion/DiffusionSolutions.lean`, under
the same names. Catalogue id DD-06.

**Proof sketch.** The thin-film profile is twice NE-02's point-source kernel; its derivatives are
computed directly as there: `∂ₓc = −x/(2Dt) · c`, `∂ₓ²c = (x²/(4D²t²) − 1/(2Dt)) · c` and
`∂ₜc = (x²/(4Dt²) − 1/(2t)) · c = D ∂ₓ²c`; at `x = 0` the first derivative vanishes. The amount on
the half-line is Mathlib's `integral_gaussian_Ioi` with `b = 1/(4Dt)`, giving
`M/√(πDt) · √(4πDt)/2 = M`.

The error function `erf z = (2/√π) ∫₀^z e^{−s²} ds` has derivative `(2/√π) e^{−z²}` by the
fundamental theorem of calculus, is odd (substitution `s ↦ −s`), and tends to `1` at `+∞` because
`∫₀^∞ e^{−s²} ds = √π/2` (`integral_gaussian_Ioi`, `intervalIntegral_tendsto_integral_Ioi`); by
oddness it tends to `−1` at `−∞`. By the chain rule the `x`-derivative of the diffusion-couple
profile is exactly the thin-film profile with amount `M = (c₂ − c₁)/2`, so `∂ₓ²c` is the thin-film
`∂ₓ` and `C²` smoothness follows from the smoothness of the thin film. With
`u = x/(2√(Dt))`, `∂ₜu = −u/(2t)`, so `∂ₜc = −x/(2t) · c_film = D ∂ₓ c_film = D ∂ₓ²c`. The limits
follow from those of `erf`: `u → ±∞` as `x → ±∞` at fixed `t > 0`, and `u → ±∞` as `t → 0⁺` at
fixed `x ≷ 0` because `2√(Dt) → 0⁺`.
-/

namespace Coelestis.DefectsDiffusion

open Real Set Filter Topology MeasureTheory
/-- The thin-film (instantaneous plane source at a free surface) profile
`c(t, x) = M / √(π D t) · exp(−x² / (4 D t))`. -/
noncomputable def thinFilmProfile (M D t x : ℝ) : ℝ :=
  M / Real.sqrt (π * D * t) * Real.exp (-x ^ 2 / (4 * D * t))

/-- The error function `erf z = (2/√π) ∫₀^z e^{−s²} ds`, defined here because Mathlib has no real
error function at the pinned version. -/
noncomputable def erf (z : ℝ) : ℝ :=
  2 / Real.sqrt π * ∫ s in (0 : ℝ)..z, Real.exp (-s ^ 2)

/-- The diffusion-couple profile
`c(t, x) = (c₁ + c₂)/2 + (c₂ − c₁)/2 · erf(x / (2√(D t)))`. -/
noncomputable def diffusionCoupleProfile (c₁ c₂ D t x : ℝ) : ℝ :=
  (c₁ + c₂) / 2 + (c₂ - c₁) / 2 * erf (x / (2 * Real.sqrt (D * t)))

/-! ### Thin film -/

lemma thinFilmProfile_hasDerivAt_x {M D t : ℝ} (hD : 0 < D) (ht : 0 < t) (y : ℝ) :
    HasDerivAt (thinFilmProfile M D t) (-y / (2 * D * t) * thinFilmProfile M D t y) y := by
  have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / (4 * D * t)) (-(2 * y) / (4 * D * t)) y := by
    have := ((hasDerivAt_pow 2 y).neg).div_const (4 * D * t)
    simpa using this
  have h2 := (h1.exp).const_mul (M / Real.sqrt (π * D * t))
  refine h2.congr_deriv ?_
  simp only [thinFilmProfile]
  field_simp
  ring

private lemma deriv_thinFilmProfile_x {M D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    deriv (thinFilmProfile M D t) = fun y => -y / (2 * D * t) * thinFilmProfile M D t y :=
  funext fun y => (thinFilmProfile_hasDerivAt_x hD ht y).deriv

lemma thinFilmProfile_hasDerivAt_xx {M D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (deriv (thinFilmProfile M D t))
      ((x ^ 2 / (4 * D ^ 2 * t ^ 2) - 1 / (2 * D * t)) * thinFilmProfile M D t x) x := by
  rw [deriv_thinFilmProfile_x hD ht]
  have h1 : HasDerivAt (fun y : ℝ => -y / (2 * D * t)) (-1 / (2 * D * t)) x := by
    simpa using ((hasDerivAt_id x).neg).div_const (2 * D * t)
  convert h1.mul (thinFilmProfile_hasDerivAt_x hD ht x) using 1
  field_simp
  ring

lemma thinFilmProfile_hasDerivAt_t {M D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => thinFilmProfile M D s x)
      ((x ^ 2 / (4 * D * t ^ 2) - 1 / (2 * t)) * thinFilmProfile M D t x) t := by
  have hc : 0 < π * D * t := by positivity
  have h1 : HasDerivAt (fun s : ℝ => -x ^ 2 / (4 * D * s)) (x ^ 2 / (4 * D * t ^ 2)) t := by
    have := (hasDerivAt_inv ht.ne').const_mul (-x ^ 2 / (4 * D))
    convert this using 1
    · funext s; rw [div_mul_eq_div_div, div_eq_mul_inv _ s]
    · field_simp
  have h2 : HasDerivAt (fun s : ℝ => Real.sqrt (π * D * s))
      ((π * D) / (2 * Real.sqrt (π * D * t))) t := by
    have := ((hasDerivAt_id t).const_mul (π * D)).sqrt (by simpa [mul_assoc] using hc.ne')
    convert this using 1
    · funext s; simp [mul_assoc]
    · simp [mul_assoc]
  have hs : 0 < Real.sqrt (π * D * t) := Real.sqrt_pos.mpr hc
  have h3 := ((h1.exp).const_mul M).div h2 hs.ne'
  have e : (fun s => thinFilmProfile M D s x) =
      fun s => M * rexp (-x ^ 2 / (4 * D * s)) / √(π * D * s) := by
    funext s; simp only [thinFilmProfile]; ring
  rw [e]
  convert h3 using 1
  simp only [thinFilmProfile]
  have hsq : Real.sqrt (π * D * t) ^ 2 = π * D * t := Real.sq_sqrt hc.le
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

lemma contDiff_thinFilmProfile (M D t : ℝ) : ContDiff ℝ 2 (thinFilmProfile M D t) := by
  unfold thinFilmProfile; fun_prop

theorem thinFilm_diffusion_equation {M D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    ContDiff ℝ 2 (thinFilmProfile M D t) ∧
      HasDerivAt (fun s => thinFilmProfile M D s x)
        (D * deriv (deriv (thinFilmProfile M D t)) x) t := by
  refine ⟨contDiff_thinFilmProfile M D t, ?_⟩
  rw [(thinFilmProfile_hasDerivAt_xx hD ht x).deriv]
  convert thinFilmProfile_hasDerivAt_t hD ht x using 1
  field_simp

theorem thinFilm_surface_noFlux {M D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (thinFilmProfile M D t) 0 0 := by
  simpa using thinFilmProfile_hasDerivAt_x (M := M) hD ht 0

theorem thinFilm_integral_Ioi {M D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), thinFilmProfile M D t x = M := by
  have hc : 0 < π * D * t := by positivity
  have e : ∀ x : ℝ, thinFilmProfile M D t x =
      M / √(π * D * t) * rexp (-(1 / (4 * D * t)) * x ^ 2) := by
    intro x; simp only [thinFilmProfile]; congr 2; ring
  simp_rw [e]
  rw [integral_const_mul, integral_gaussian_Ioi]
  have hb : π / (1 / (4 * D * t)) = 2 ^ 2 * (π * D * t) := by field_simp; ring
  rw [hb, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2) (π * D * t),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hs : 0 < Real.sqrt (π * D * t) := Real.sqrt_pos.mpr hc
  field_simp

/-! ### Error function -/

lemma erf_hasDerivAt (z : ℝ) : HasDerivAt erf (2 / √π * rexp (-z ^ 2)) z :=
  (((show Continuous fun s : ℝ => rexp (-s ^ 2) by fun_prop).integral_hasStrictDerivAt
    0 z).hasDerivAt).const_mul (2 / √π)

private lemma erf_hasDerivAt_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => erf (f y)) (2 / √π * rexp (-f x ^ 2) * f') x :=
  (erf_hasDerivAt (f x)).comp x hf

lemma erf_neg (z : ℝ) : erf (-z) = -erf z := by
  unfold erf
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := z) (fun s : ℝ => rexp (-s ^ 2))
  simp only [neg_sq, neg_zero] at h
  rw [intervalIntegral.integral_symm, ← h]
  ring

lemma erf_tendsto_atTop : Tendsto erf atTop (𝓝 1) := by
  have hint : IntegrableOn (fun s : ℝ => rexp (-s ^ 2)) (Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq one_pos).integrableOn (s := Ioi 0)
  have h := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hv : ∫ s in Ioi (0 : ℝ), rexp (-s ^ 2) = √π / 2 := by
    simpa using integral_gaussian_Ioi 1
  rw [hv] at h
  have hpi : 0 < √π := Real.sqrt_pos.mpr pi_pos
  have h2 := h.const_mul (2 / √π)
  have h1 : 2 / √π * (√π / 2) = 1 := by field_simp
  rw [h1] at h2
  exact h2

lemma erf_tendsto_atBot : Tendsto erf atBot (𝓝 (-1)) := by
  have h := (erf_tendsto_atTop.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun z => ?_
  simp [erf_neg]

/-! ### Diffusion couple -/

lemma sqrt_pi_mul (D t : ℝ) : √(π * D * t) = √π * √(D * t) := by
  rw [mul_assoc, Real.sqrt_mul pi_pos.le]

lemma diffusionCoupleProfile_hasDerivAt_x {c₁ c₂ D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (diffusionCoupleProfile c₁ c₂ D t) (thinFilmProfile ((c₂ - c₁) / 2) D t x) x := by
  have hDt : 0 < D * t := by positivity
  have hs : 0 < √(D * t) := Real.sqrt_pos.mpr hDt
  have hu : HasDerivAt (fun y => erf (y / (2 * √(D * t))))
      (2 / √π * rexp (-(x / (2 * √(D * t))) ^ 2) * (1 / (2 * √(D * t)))) x :=
    erf_hasDerivAt_comp ((hasDerivAt_id' x).div_const _)
  have h : HasDerivAt (diffusionCoupleProfile c₁ c₂ D t)
      ((c₂ - c₁) / 2 * (2 / √π * rexp (-(x / (2 * √(D * t))) ^ 2) * (1 / (2 * √(D * t))))) x :=
    (hu.const_mul ((c₂ - c₁) / 2)).const_add ((c₁ + c₂) / 2)
  refine h.congr_deriv ?_
  have hsq : (x / (2 * √(D * t))) ^ 2 = x ^ 2 / (4 * D * t) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hDt.le]; ring
  have hpi : 0 < √π := Real.sqrt_pos.mpr pi_pos
  rw [hsq, thinFilmProfile, sqrt_pi_mul]
  field_simp

lemma deriv_diffusionCoupleProfile_x {c₁ c₂ D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    deriv (diffusionCoupleProfile c₁ c₂ D t) = thinFilmProfile ((c₂ - c₁) / 2) D t :=
  funext fun x => (diffusionCoupleProfile_hasDerivAt_x hD ht x).deriv

lemma diffusionCoupleProfile_hasDerivAt_t {c₁ c₂ D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => diffusionCoupleProfile c₁ c₂ D s x)
      (-x / (2 * t) * thinFilmProfile ((c₂ - c₁) / 2) D t x) t := by
  have hDt : 0 < D * t := by positivity
  have hs : 0 < √(D * t) := Real.sqrt_pos.mpr hDt
  have hsqrt : HasDerivAt (fun s : ℝ => 2 * √(D * s)) (2 * (D / (2 * √(D * t)))) t := by
    have := ((hasDerivAt_id t).const_mul D).sqrt (by simpa using hDt.ne')
    simpa using this.const_mul 2
  have hu : HasDerivAt (fun s : ℝ => x / (2 * √(D * s)))
      ((0 * (2 * √(D * t)) - x * (2 * (D / (2 * √(D * t))))) / (2 * √(D * t)) ^ 2) t :=
    (hasDerivAt_const t x).div hsqrt (by positivity)
  have h : HasDerivAt (fun s => diffusionCoupleProfile c₁ c₂ D s x)
      ((c₂ - c₁) / 2 * (2 / √π * rexp (-(x / (2 * √(D * t))) ^ 2) *
        ((0 * (2 * √(D * t)) - x * (2 * (D / (2 * √(D * t))))) / (2 * √(D * t)) ^ 2))) t :=
    ((erf_hasDerivAt_comp hu).const_mul ((c₂ - c₁) / 2)).const_add ((c₁ + c₂) / 2)
  refine h.congr_deriv ?_
  have hsq : (x / (2 * √(D * t))) ^ 2 = x ^ 2 / (4 * D * t) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hDt.le]; ring
  have hsq' : √(D * t) ^ 2 = D * t := Real.sq_sqrt hDt.le
  have hpi : 0 < √π := Real.sqrt_pos.mpr pi_pos
  simp only [thinFilmProfile, hsq, sqrt_pi_mul]
  field_simp
  rw [hsq']
  ring

theorem diffusionCouple_diffusion_equation {c₁ c₂ D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    ContDiff ℝ 2 (diffusionCoupleProfile c₁ c₂ D t) ∧
      HasDerivAt (fun s => diffusionCoupleProfile c₁ c₂ D s x)
        (D * deriv (deriv (diffusionCoupleProfile c₁ c₂ D t)) x) t := by
  refine ⟨?_, ?_⟩
  · have h21 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
    rw [h21, contDiff_succ_iff_deriv]
    refine ⟨fun y => (diffusionCoupleProfile_hasDerivAt_x hD ht y).differentiableAt,
      by simp, ?_⟩
    rw [deriv_diffusionCoupleProfile_x hD ht]
    exact (contDiff_thinFilmProfile _ D t).of_le (by norm_num)
  · rw [deriv_diffusionCoupleProfile_x hD ht, (thinFilmProfile_hasDerivAt_x hD ht x).deriv]
    convert diffusionCoupleProfile_hasDerivAt_t (c₁ := c₁) (c₂ := c₂) hD ht x using 1
    field_simp

theorem diffusionCouple_tendsto_atBot {c₁ c₂ D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    Tendsto (diffusionCoupleProfile c₁ c₂ D t) atBot (𝓝 c₁) := by
  have hs : 0 < 2 * √(D * t) := by positivity
  have h := ((erf_tendsto_atBot.comp (tendsto_id.atBot_div_const hs)).const_mul
    ((c₂ - c₁) / 2)).const_add ((c₁ + c₂) / 2)
  rwa [show (c₁ + c₂) / 2 + (c₂ - c₁) / 2 * -1 = c₁ by ring] at h

theorem diffusionCouple_tendsto_atTop {c₁ c₂ D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    Tendsto (diffusionCoupleProfile c₁ c₂ D t) atTop (𝓝 c₂) := by
  have hs : 0 < 2 * √(D * t) := by positivity
  have h := ((erf_tendsto_atTop.comp (tendsto_id.atTop_div_const hs)).const_mul
    ((c₂ - c₁) / 2)).const_add ((c₁ + c₂) / 2)
  rwa [show (c₁ + c₂) / 2 + (c₂ - c₁) / 2 * 1 = c₂ by ring] at h

lemma tendsto_two_sqrt_nhdsGT {D : ℝ} (hD : 0 < D) :
    Tendsto (fun s : ℝ => 2 * √(D * s)) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have : Continuous fun s : ℝ => 2 * √(D * s) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have : 0 < D * s := mul_pos hD hs
    exact mem_Ioi.mpr (by positivity)

theorem diffusionCouple_tendsto_initial_neg {c₁ c₂ D x : ℝ} (hD : 0 < D) (hx : x < 0) :
    Tendsto (fun t => diffusionCoupleProfile c₁ c₂ D t x) (𝓝[>] 0) (𝓝 c₁) := by
  have hu : Tendsto (fun s : ℝ => x / (2 * √(D * s))) (𝓝[>] 0) atBot := by
    simp_rw [div_eq_mul_inv]
    exact (tendsto_inv_nhdsGT_zero.comp (tendsto_two_sqrt_nhdsGT hD)).const_mul_atTop_of_neg hx
  have h := ((erf_tendsto_atBot.comp hu).const_mul ((c₂ - c₁) / 2)).const_add ((c₁ + c₂) / 2)
  rwa [show (c₁ + c₂) / 2 + (c₂ - c₁) / 2 * -1 = c₁ by ring] at h

theorem diffusionCouple_tendsto_initial_pos {c₁ c₂ D x : ℝ} (hD : 0 < D) (hx : 0 < x) :
    Tendsto (fun t => diffusionCoupleProfile c₁ c₂ D t x) (𝓝[>] 0) (𝓝 c₂) := by
  have hu : Tendsto (fun s : ℝ => x / (2 * √(D * s))) (𝓝[>] 0) atTop := by
    simp_rw [div_eq_mul_inv]
    exact (tendsto_inv_nhdsGT_zero.comp (tendsto_two_sqrt_nhdsGT hD)).const_mul_atTop hx
  have h := ((erf_tendsto_atTop.comp hu).const_mul ((c₂ - c₁) / 2)).const_add ((c₁ + c₂) / 2)
  rwa [show (c₁ + c₂) / 2 + (c₂ - c₁) / 2 * 1 = c₂ by ring] at h

end Coelestis.DefectsDiffusion
