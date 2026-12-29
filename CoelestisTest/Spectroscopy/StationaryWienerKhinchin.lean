import Coelestis.Spectroscopy.StationaryWienerKhinchin

/-!
# SP-13 · Tests for the model-free Wiener–Khinchin theorem

Witness: static Gaussian frequency disorder (inhomogeneous broadening), the dipole
`D(ω, t) = exp(iωt)` with the frequency `ω ~ N(0, 1)`. It is jointly continuous, has unit
second moment, and its autocorrelation is the characteristic function
`E exp(i(t - s)ω) = exp(-(t - s)²/2)`, an integrable function of the lag only. So every
hypothesis of SP-13.10–SP-13.11 holds, with no finite-window joint integrability supplied by
hand. Known answers: the autocorrelation is `1` at zero lag and equals the second moment.
-/

set_option autoImplicit false

namespace CoelestisTest.Spectroscopy

open Coelestis.Spectroscopy MeasureTheory ProbabilityTheory Filter Set
open scoped ComplexConjugate Topology FourierTransform

/-- Dipole with a random static frequency `ω`. -/
noncomputable def staticDisorderDipole (ω t : ℝ) : ℂ := Complex.exp (↑(ω * t) * Complex.I)

/-- Gaussian autocorrelation of the static-disorder dipole. -/
noncomputable def staticDisorderCorrelation (τ : ℝ) : ℂ := (Real.exp (-τ ^ 2 / 2) : ℂ)

lemma staticDisorder_measurable :
    Measurable (fun p : ℝ × ℝ => staticDisorderDipole p.1 p.2) := by
  unfold staticDisorderDipole
  exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
    Complex.exp (↑(p.1 * p.2) * Complex.I)).measurable

lemma staticDisorder_norm (ω t : ℝ) : ‖staticDisorderDipole ω t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma staticDisorder_secondMoment (t : ℝ) :
    Integrable (fun ω => ‖staticDisorderDipole ω t‖ ^ 2) (gaussianReal 0 1) := by
  simp_rw [staticDisorder_norm, one_pow]
  exact integrable_const _

lemma staticDisorder_stationary (t s : ℝ) :
    (∫ ω, staticDisorderDipole ω t * conj (staticDisorderDipole ω s) ∂(gaussianReal 0 1)) =
      staticDisorderCorrelation (t - s) := by
  have hpt : ∀ ω : ℝ, staticDisorderDipole ω t * conj (staticDisorderDipole ω s) =
      Complex.exp (↑(t - s) * ↑ω * Complex.I) := by
    intro ω
    unfold staticDisorderDipole
    rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  simp_rw [hpt]
  rw [← charFun_apply_real, charFun_gaussianReal, staticDisorderCorrelation,
    Complex.ofReal_exp]
  congr 1
  push_cast
  ring

lemma staticDisorder_correlation_integrable : Integrable staticDisorderCorrelation := by
  have h := (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).ofReal (𝕜 := ℂ)
  refine h.congr (Eventually.of_forall fun τ => ?_)
  simp only [staticDisorderCorrelation]
  congr 2
  ring

/-- Known answer: unit autocorrelation at zero lag. -/
example : staticDisorderCorrelation 0 = 1 := by
  simp [staticDisorderCorrelation]

/-- Known answer: the second moment equals `Re C(0) = 1`. -/
example (t : ℝ) : (∫ ω, ‖staticDisorderDipole ω t‖ ^ 2 ∂(gaussianReal 0 1)) = 1 := by
  simp_rw [staticDisorder_norm, one_pow]
  simp

/-- Witness for `stationary_joint_integrable_of_second_moment`: finite-window joint integrability is derived for the
static-disorder dipole at every window length. -/
example (ν T : ℝ) :
    Integrable (fun p : ℝ × (ℝ × ℝ) =>
      demodulatedDipole staticDisorderDipole ν p.1 p.2.1 *
        conj (demodulatedDipole staticDisorderDipole ν p.1 p.2.2))
      ((gaussianReal 0 1).prod ((volume.restrict (Icc 0 T)).prod
        (volume.restrict (Icc 0 T)))) :=
  stationary_joint_integrable_of_second_moment _ _ _ ν T staticDisorder_measurable
    staticDisorder_secondMoment staticDisorder_stationary

/-- Witness for SP-13.10 and SP-13.11: the Gaussian inhomogeneous line shape is the
real-window Wiener–Khinchin limit, and it is real and nonnegative. -/
example (ν : ℝ) :
    Tendsto (fun T : ℝ => (T⁻¹ : ℝ) •
      (∫ ω, (↑(‖∫ t in Icc 0 T, demodulatedDipole staticDisorderDipole ν ω t‖ ^ 2) : ℂ)
        ∂(gaussianReal 0 1)))
      atTop (𝓝 (𝓕 staticDisorderCorrelation ν)) ∧
    (𝓕 staticDisorderCorrelation ν).im = 0 ∧ 0 ≤ (𝓕 staticDisorderCorrelation ν).re :=
  ⟨stationary_expected_periodogram_tendsto_atTop _ _ _ ν staticDisorder_measurable
      staticDisorder_secondMoment staticDisorder_stationary
      staticDisorder_correlation_integrable,
    stationary_spectrum_real_nonneg_of_second_moment _ _ _ ν staticDisorder_measurable
      staticDisorder_secondMoment staticDisorder_stationary
      staticDisorder_correlation_integrable⟩

end CoelestisTest.Spectroscopy
