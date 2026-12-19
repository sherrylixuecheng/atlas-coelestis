import AnalysisBase.HarmonicAnalysis.FourierConvolutionL1
import LandauDamping.Limit.SourceApproximation.HeatStrongConvergence
import LandauDamping.Book.Independent.SourceInverseSlice

/-! # The normalized Gaussian cutoff convention
The Fourier prefactor is identified by unit mass at frequency zero, avoiding any extra
normalization assumption or repeated fractional-power arithmetic.
-/

namespace LandauDamping.Limit
open CylinderFourier FieldTrace MeasureTheory FourierTransform
open scoped FourierTransform RealInnerProductSpace Convolution
noncomputable section
variable {d : ℕ}

/-- The exact transform of the unit-mass cutoff kernel, in Mathlib's frequency convention. -/
theorem fourier_thetaepsHeatC {eps : ℝ} (heps : 0 < eps)
    (w : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun eta : EuclideanSpace ℝ (Fin d) => (thetaepsHeat eps eta : ℂ)) w =
      (Real.exp (-(4 * Real.pi ^ 2 * eps ^ 2 * ‖w‖ ^ 2)) : ℂ) := by
  let q : ℝ := (4 * eps ^ 2)⁻¹
  let C : ℂ := ((4 * Real.pi * eps ^ 2) ^ (-(d : ℝ) / 2) : ℝ)
  let g := fun eta : EuclideanSpace ℝ (Fin d) => Complex.exp (-(q : ℂ) * ‖eta‖ ^ 2)
  have hq : 0 < q := by dsimp [q]; positivity
  have hfun : (fun eta : EuclideanSpace ℝ (Fin d) => (thetaepsHeat eps eta : ℂ)) = C • g := by
    funext eta
    simp only [Pi.smul_apply, smul_eq_mul]
    dsimp [thetaepsHeat, C, g, q]
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  let B : ℂ := C * (Real.pi / (q : ℂ)) ^
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) / 2 : ℂ)
  have hf (z : EuclideanSpace ℝ (Fin d)) :
      𝓕 (fun eta : EuclideanSpace ℝ (Fin d) => (thetaepsHeat eps eta : ℂ)) z =
      B * Complex.exp (-Real.pi ^ 2 * ‖z‖ ^ 2 / (q : ℂ)) := by
    have hscalar : 𝓕 (C • g) z = C * 𝓕 g z :=
      congrFun (VectorFourier.fourierIntegral_const_smul _ _ _ g C) z
    rw [hfun, hscalar]
    rw [fourier_gaussian_innerProductSpace (show 0 < (q : ℂ).re from hq)]
    simp only [B, mul_assoc]
  have hzero : 𝓕 (fun eta : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat eps eta : ℂ)) 0 = 1 := by
    rw [Real.fourier_eq']
    simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, one_smul]
    change (∫ eta : EuclideanSpace ℝ (Fin d), Complex.ofRealLI (thetaepsHeat eps eta)) = 1
    rw [Complex.ofRealLI.integral_comp_comm, integral_thetaepsHeat heps]
    rfl
  have hB : B = 1 := by
    simpa only [norm_zero, Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0),
      mul_zero, zero_div, Complex.exp_zero, mul_one] using (hf 0).symm.trans hzero
  rw [hf w, hB, one_mul, Complex.ofReal_exp]
  congr 1
  dsimp [q]
  push_cast
  field_simp

/-- Gaussian convolution in velocity frequency is multiplication by the unnormalized Gaussian
in physical velocity. The coefficient only needs L1 regularity. -/
theorem inverseVelSlice_heatConvolution {eps : ℝ} (heps : 0 < eps)
    {b : EuclideanSpace ℝ (Fin d) → ℂ} (hb : Integrable b)
    (v : EuclideanSpace ℝ (Fin d)) :
    IndepMV.inverseVelSlice (heatConvolution eps b) v =
      (Real.exp (-eps ^ 2 * ‖v‖ ^ 2) : ℂ) * IndepMV.inverseVelSlice b v := by
  have hc : heatConvolution eps b =
      (fun eta : EuclideanSpace ℝ (Fin d) => (thetaepsHeat eps eta : ℂ))
        ⋆[ContinuousLinearMap.mul ℂ ℂ] b := rfl
  have hi : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat eps eta : ℂ)) :=
    Complex.ofRealCLM.integrable_comp (integrable_thetaepsHeat heps)
  rw [IndepMV.inverseVelSlice_eq_fourier, hc,
    Real.fourier_mul_convolution_eq_of_integrable hi hb,
    fourier_thetaepsHeatC heps, IndepMV.inverseVelSlice_eq_fourier]
  have he : -(4 * Real.pi ^ 2 * eps ^ 2 *
      ‖(-(2 * Real.pi)⁻¹ : ℝ) • v‖ ^ 2) = -eps ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [Real.pi_ne_zero]
    ring
  rw [he]
  ring

end
end LandauDamping.Limit
