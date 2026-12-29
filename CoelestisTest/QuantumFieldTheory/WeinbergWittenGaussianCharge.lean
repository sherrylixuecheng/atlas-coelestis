import Coelestis.QuantumFieldTheory.WeinbergWittenGaussianCharge

set_option autoImplicit false

open Filter MeasureTheory Complex Coelestis.QuantumFieldTheory
open scoped FourierTransform Topology

namespace CoelestisTest.QuantumFieldTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

private noncomputable def testGaussian (x : V) : ℂ :=
  cexp (-(Real.pi : ℂ) * ‖x‖ ^ 2)

private noncomputable def testPacket (w p : V) : ℂ := testGaussian w * testGaussian p

private theorem piComplexNonzero : (Real.pi : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

private theorem testIntegral : (∫ x : V, testGaussian x) = 1 := by
  unfold testGaussian
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm (V := V) (b := (Real.pi : ℂ))
    Real.pi_pos, div_self piComplexNonzero, Complex.one_cpow]

private theorem testMarginal : (fun w : V ↦ ∫ p : V, testPacket w p) = testGaussian := by
  funext w
  simp [testPacket, integral_const_mul, testIntegral]

-- The joint kernel is integrable, and the nonzero limit follows from the
-- computed diagonal after checking continuity of the reduced kernel.
example : Tendsto (weinbergWittenGaussianCharge (V := V) testPacket) atTop (𝓝 1) := by
  have hGauss : Integrable (testGaussian (V := V)) := by
    unfold testGaussian
    simpa only [zero_mul, add_zero] using
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (b := (Real.pi : ℂ)) Real.pi_pos (0 : ℂ) (0 : V))
  have hCont : ContinuousAt (fun w : V ↦ ∫ p : V, testPacket w p) 0 := by
    rw [testMarginal]
    exact (show Continuous testGaussian from by unfold testGaussian; fun_prop).continuousAt
  have h := weinberg_witten_gaussian_charge_tendsto_diagonal testPacket
    (hGauss.mul_prod hGauss) hCont
  have hAtZero : (∫ p : V, testPacket 0 p) = 1 :=
    (congrFun (testMarginal (V := V)) (0 : V)).trans (by simp [testGaussian])
  rwa [hAtZero] at h

-- A fixed finite cutoff multiplies the self-Fourier Gaussian by a second copy.
example : weinbergWittenGaussianCharge (V := V) testPacket Real.pi⁻¹ =
    (1 / 2 : ℂ) ^ (Module.finrank ℝ V / 2 : ℂ) := by
  have hFourier : 𝓕 (testGaussian (V := V)) = testGaussian := by
    funext x
    unfold testGaussian
    rw [fourier_gaussian_innerProductSpace (V := V) (b := (Real.pi : ℂ))
      Real.pi_pos, div_self piComplexNonzero, Complex.one_cpow, one_mul]
    congr 1
    field_simp [piComplexNonzero]
  unfold weinbergWittenGaussianCharge
  rw [testMarginal, hFourier]
  have hIntegrand (x : V) :
      cexp (-((Real.pi⁻¹ : ℝ) : ℂ)⁻¹ * ‖x‖ ^ 2) * testGaussian x =
        cexp (-(2 * (Real.pi : ℂ)) * ‖x‖ ^ 2) := by
    rw [testGaussian, ← Complex.exp_add, Complex.ofReal_inv, inv_inv]
    congr 1
    ring
  simp only [hIntegrand]
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm (V := V) (b := 2 * (Real.pi : ℂ))
    (by simpa [Complex.mul_re] using mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)]
  have hRatio : (Real.pi : ℂ) / (2 * (Real.pi : ℂ)) = 1 / 2 := by
    field_simp [piComplexNonzero]
  rw [hRatio]

end CoelestisTest.QuantumFieldTheory
