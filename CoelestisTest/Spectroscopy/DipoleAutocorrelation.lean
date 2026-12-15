import Coelestis.Spectroscopy.DipoleAutocorrelation

/-! Nonzero pulse and exponential covariance checks for SP-17. -/

namespace CoelestisTest.Spectroscopy

open Coelestis.Spectroscopy MeasureTheory Set
open scoped ComplexConjugate FourierTransform

private noncomputable def unitPulse : ℝ → ℂ :=
  (Icc (0 : ℝ) 1).indicator (fun _ => 1)

private theorem unitPulse_integrable : Integrable unitPulse := by
  rw [unitPulse, integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (by simp)

example : 𝓕 (dipoleAutocorrelation unitPulse) 0 = 1 := by
  have hDC : 𝓕 unitPulse 0 = 1 := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp [unitPulse, integral_indicator_const (1 : ℂ) measurableSet_Icc]
  rw [fourier_dipoleAutocorrelation unitPulse_integrable, hDC]
  norm_num

private noncomputable def lagWindow : ℝ → ℂ :=
  (Icc (-1 : ℝ) 1).indicator (fun _ => 1)

example : 𝓕 lagWindow 0 = (2 : ℂ) * ↑(∫ t in Ioi (0 : ℝ), lagWindow t).re := by
  have hInt : Integrable lagWindow := by
    rw [lagWindow, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp)
  have hHerm (t : ℝ) : lagWindow (-t) = conj (lagWindow t) := by
    have hmem : -t ∈ Icc (-1 : ℝ) 1 ↔ t ∈ Icc (-1 : ℝ) 1 := by
      simp only [mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    simp [lagWindow, indicator_apply, hmem]
  simpa using fourier_hermitianCorrelation hInt hHerm 0

example :
    (∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (-s)) = Real.exp (-1) := by
  simpa using exponentialCovariance_phaseHalfVariance 1 (τ := 1) (t := 1)
    (by norm_num) (by norm_num)

end CoelestisTest.Spectroscopy
