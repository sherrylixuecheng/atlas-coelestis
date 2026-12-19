import Coelestis.SolidElectronic.EffectiveMassContinuumScaling

open Coelestis.SolidElectronic
open Set MeasureTheory
open scoped InnerProductSpace

-- An explicit weak kernel and constant envelope have convolution energy 2δ².
example (δ : ℝ) (hδ : 0 < δ) :
    continuumEnvelopeAction (-δ) δ (fun _ => 0) (fun _ => (δ : ℂ)) (fun _ => 1) 0 =
      (2 * δ ^ 2 : ℝ) := by
  have hwin : -δ ≤ δ := by linarith
  rw [continuumEnvelopeAction, setIntegral_const, Real.volume_real_Icc_of_le hwin]
  push_cast
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_neg, zero_add, mul_one]
  ring

-- A constant unit fibre state solves the nonzero convolution equation on [-1,1].
example : ‖effectiveMassLeakage (1 : ℂ) 1‖ ≤
    (∫ q in Icc (-1 : ℝ) 1, ‖(2 : ℂ)‖ * ‖(1 : ℂ)‖) / 1 := by
  refine effective_mass_continuum_gap_leakage (-1) 1 (1 : ℂ) (by simp)
    (fun _ => 1) (fun _ => 2) (0 : ℂ →ₗ[ℂ] ℂ) ?_ 0 4 1 0 (by norm_num) ?_ ?_ ?_
  · intro x y
    simp
  · simp
  · intro v hv
    have hv' : v = 0 := by simpa [RCLike.inner_apply] using hv
    simp [hv']
  · have hwin : (-1 : ℝ) ≤ 1 := by norm_num
    rw [setIntegral_const, Real.volume_real_Icc_of_le hwin]
    norm_num [Complex.real_smul, smul_eq_mul]
