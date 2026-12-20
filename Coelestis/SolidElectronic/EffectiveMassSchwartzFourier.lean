import Coelestis.SolidElectronic.EffectiveMassContinuumWindow
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Tactic

/-!
# BS-09 · Real-space identification for a band-limited Schwartz envelope

For a one-dimensional Schwartz envelope and Schwartz scalar potential,
Mathlib's Fourier transform uses cycles per unit length. A quadratic
dispersion `ε₀ + invMass * p² / 2` therefore corresponds to the position-space
operator `ε₀ - invMass * ∂² / (8π²)`. Multiplication by the potential becomes
convolution with its Fourier transform. If the Fourier envelope vanishes
off the retained interval, the full convolution agrees with the window
integral in `continuumEnvelopeAction`.

The theorem identifies the already projected scalar operator. Bloch
projection from a microscopic Hamiltonian and convergence of its
solutions are separate problems.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open FourierTransform MeasureTheory Set
open scoped SchwartzMap Convolution

namespace Coelestis.SolidElectronic

/-- Position-space quadratic effective-mass action in cycles-frequency convention. -/
noncomputable def effectiveMassSchwartzAction (ε₀ invMass : ℝ) (V f : 𝓢(ℝ, ℂ)) :
    𝓢(ℝ, ℂ) :=
  (ε₀ : ℂ) • f -
    ((invMass : ℂ) / (2 * (2 * (Real.pi : ℂ)) ^ 2)) •
      SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ f) +
    SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f V

private theorem fourier_schwartz_derivative (f : 𝓢(ℝ, ℂ)) (p : ℝ) :
    (𝓕 (SchwartzMap.derivCLM ℂ ℂ f)) p =
      (2 * (Real.pi : ℂ) * Complex.I * (p : ℂ)) * (𝓕 f) p := by
  have hDerivative : (⇑(SchwartzMap.derivCLM ℂ ℂ f) : ℝ → ℂ) = deriv f :=
    funext (SchwartzMap.derivCLM_apply ℂ f)
  have hIntegrable : Integrable (deriv f) := hDerivative ▸ (SchwartzMap.derivCLM ℂ ℂ f).integrable
  rw [SchwartzMap.fourier_coe, hDerivative, Real.fourier_deriv f.integrable f.differentiable hIntegrable]
  rfl

private theorem fourier_schwartz_product (f V : 𝓢(ℝ, ℂ)) :
    𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f V) =
      SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 f) (𝓕 V) := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  have hTwice (g : 𝓢(ℝ, ℂ)) (x : ℝ) : (𝓕 (𝓕 g)) (-x) = g x := by
    calc
      _ = (𝓕⁻ (𝓕 g)) x := by
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
        rfl
      _ = _ := by rw [fourierInv_fourier_eq]
  have hInverse : 𝓕⁻ (SchwartzMap.convolution B (𝓕 f) (𝓕 V)) =
      SchwartzMap.pairing B f V := by
    ext x : 1
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
    change (𝓕 (SchwartzMap.convolution B (𝓕 f) (𝓕 V))) (-x) = _
    rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
      SchwartzMap.pairing_apply_apply, hTwice, hTwice]
  change 𝓕 (SchwartzMap.pairing B f V) = _
  rw [← hInverse, fourier_fourierInv_eq]

/-- Fourier transformation identifies the real-space action with the projected window action. -/
theorem fourier_effectiveMassSchwartzAction (ε₀ invMass lo hi : ℝ) (V f : 𝓢(ℝ, ℂ))
    (hSupport : ∀ q ∉ Icc lo hi, (𝓕 f) q = 0) (p : ℝ) :
    (𝓕 (effectiveMassSchwartzAction ε₀ invMass V f)) p =
      continuumEnvelopeAction lo hi (envelopeDispersion ε₀ invMass) (↑(𝓕 V : 𝓢(ℝ, ℂ))) (↑(𝓕 f : 𝓢(ℝ, ℂ))) p := by
  have hPotential :
      (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 f) (𝓕 V)) p =
        ∫ q in Icc lo hi, (𝓕 V) (p - q) * (𝓕 f) q := by
    rw [SchwartzMap.convolution_apply, MeasureTheory.convolution_def]
    simp only [ContinuousLinearMap.mul_apply', mul_comm]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun q hq => by simp [hSupport q hq])).symm
  have hQuadratic :
      ((invMass : ℂ) / (2 * (2 * (Real.pi : ℂ)) ^ 2)) *
        (2 * (Real.pi : ℂ) * Complex.I * (p : ℂ)) ^ 2 =
      -(invMass : ℂ) * (p : ℂ) ^ 2 / 2 := by
    have hPi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [mul_pow, mul_pow, mul_pow, Complex.I_sq]
    field_simp
  unfold effectiveMassSchwartzAction continuumEnvelopeAction envelopeDispersion
  rw [FourierTransform.fourier_add, FourierTransform.fourier_sub,
    FourierTransform.fourier_smul, FourierTransform.fourier_smul, fourier_schwartz_product]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul,
    fourier_schwartz_derivative, hPotential, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  linear_combination -((𝓕 f) p) * hQuadratic

end Coelestis.SolidElectronic
