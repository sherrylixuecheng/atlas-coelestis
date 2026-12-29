import PDE.Analysis.Fourier.SineSeries.IntervalReflection

/-!
# MK-14 · Continuous representatives of absolutely summable real sine modes

An absolutely summable Fourier sequence with opposite coefficients at
opposite frequencies and imaginary coefficients reconstructs a
continuous real odd function on the period-two circle. The normalized
interval profile has zero endpoint values. Conversely, the Fourier
coefficients of a continuous real odd circle profile are the
imaginary sine integrals over the positive unit interval.

This links the frozen-source remainder and the Laplacian heat-mode
estimates to the fixed-time Dirichlet inverse.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped ENNReal Topology Interval ComplexConjugate

namespace Coelestis.Microstructure

set_option maxHeartbeats 1000000 in
/-- An absolutely summable odd imaginary coefficient family has a
continuous real odd Fourier representative. -/
theorem allenCahn_interval_absolute_sine_reconstruction (c : ℤ → ℂ)
    (hc : Summable (fun k => ‖c k‖))
    (hOdd : ∀ k, c (-k) = -c k) (hReal : ∀ k, conj (c k) = -c k) :
    ∃ U : C(AddCircle (2 : ℝ), ℂ), AddCircle.fourierCoeff U = c ∧
      (∀ x, U (-x) = -U x) ∧ ∀ x, (U x).im = 0 := by
  let term (k : ℤ) : C(AddCircle (2 : ℝ), ℂ) := c k • AddCircle.fourier k
  have hSum : Summable term := hc.of_norm_bounded fun k => by
    simp only [term, norm_smul, AddCircle.fourier_norm, mul_one, le_refl]
  let U : C(AddCircle (2 : ℝ), ℂ) := ∑' k, term k
  have hPoint (x : AddCircle (2 : ℝ)) :
      HasSum (fun k => c k * AddCircle.fourier k x) (U x) :=
    (ContinuousMap.evalCLM ℂ x).hasSum hSum.hasSum
  have hNegFourier (k : ℤ) (x : AddCircle (2 : ℝ)) :
      AddCircle.fourier k (-x) = AddCircle.fourier (-k) x := by
    simp only [AddCircle.fourier_apply, smul_neg, neg_smul]
  refine ⟨U, ?_, ?_, ?_⟩
  · apply AddCircle.fourierCoeff_eq_of_hasSum_of_summable_norm _ hc
    intro x
    simpa only [smul_eq_mul, mul_comm] using hPoint x
  · intro x
    have h := (Equiv.neg ℤ).hasSum_iff.mpr (hPoint x).neg
    have hTerm : (fun k => c k * AddCircle.fourier k (-x)) =
        (fun k => -(c (-k) * AddCircle.fourier (-k) x)) := by
      funext k
      rw [hNegFourier, hOdd, neg_mul, neg_neg]
    have hNegPoint := hPoint (-x)
    rw [hTerm] at hNegPoint
    exact hNegPoint.unique h
  · intro x
    have hConj := Complex.conjLIE.toLinearIsometry.toContinuousLinearMap.hasSum (hPoint x)
    change HasSum (fun k => conj (c k * AddCircle.fourier k x)) (conj (U x)) at hConj
    have h := (Equiv.neg ℤ).hasSum_iff.mpr (hPoint x)
    have hTerm : (fun k => conj (c k * AddCircle.fourier k x)) =
        (fun k => c (-k) * AddCircle.fourier (-k) x) := by
      funext k
      rw [map_mul, hReal, hOdd, AddCircle.fourier_neg]
    rw [hTerm] at hConj
    have heq := congrArg Complex.im (hConj.unique h)
    simp only [Complex.conj_im] at heq
    linarith only [heq]

set_option maxHeartbeats 1000000 in
/-- The Fourier coefficient of a continuous real odd profile is its
normalized unit-interval sine moment multiplied by minus i. -/
theorem allenCahn_interval_real_odd_sine_moment (U : C(AddCircle (2 : ℝ), ℂ))
    (hOdd : ∀ x, U (-x) = -U x) (hReal : ∀ x, (U x).im = 0) (k : ℤ) :
    AddCircle.fourierCoeff U k =
      -Complex.I * (∫ x in (0 : ℝ)..1, (U (x : AddCircle (2 : ℝ))).re *
        Real.sin ((k : ℝ) * Real.pi * x) : ℝ) := by
  let f := fun x : ℝ => (U (x : AddCircle (2 : ℝ))).re
  have hF : Continuous f := Complex.continuous_re.comp (U.continuous.comp (AddCircle.continuous_mk' 2))
  have hRealVal (x : AddCircle (2 : ℝ)) : ((U x).re : ℂ) = U x := by
    apply Complex.ext <;> simp [hReal]
  have hFNeg (x : ℝ) : f (-x) = -f x := by
    change (U (-(x : AddCircle (2 : ℝ)))).re = -(U (x : AddCircle (2 : ℝ))).re
    rw [hOdd, Complex.neg_re]
  have hZero : f 0 = 0 := by
    have h := hFNeg 0
    simp only [neg_zero] at h
    linarith only [h]
  have hOne : f 1 = 0 := by
    have hPeriod := AddCircle.coe_add_period (2 : ℝ) (-1)
    have hCircle : ((1 : ℝ) : AddCircle (2 : ℝ)) = ((-1 : ℝ) : AddCircle (2 : ℝ)) := by
      simpa only [show (-1 : ℝ) + 2 = 1 by norm_num] using hPeriod
    have hEq : f 1 = f (-1) := congrArg (fun x : AddCircle (2 : ℝ) => (U x).re) hCircle
    have h := hFNeg 1
    linarith only [h, hEq]
  let H := oddIntervalMap f hF.continuousOn hZero hOne
  have hEq : H = U := by
    ext x
    let y := AddCircle.equivIoc (2 : ℝ) (-1) x
    have hy : (y : ℝ) ∈ Ioc (-1 : ℝ) 1 := by
      simpa only [show (-1 : ℝ) + 2 = 1 by norm_num] using y.property
    have hxy : ((y : ℝ) : AddCircle (2 : ℝ)) = x :=
      (AddCircle.equivIoc (2 : ℝ) (-1)).symm_apply_apply x
    rw [← hxy]
    change oddIntervalMap f hF.continuousOn hZero hOne ((y : ℝ) : AddCircle (2 : ℝ)) = _
    rw [oddIntervalMap_coe hF.continuousOn hZero hOne (Ioc_subset_Icc_self hy)]
    have hReflection : oddReflection f (y : ℝ) = f (y : ℝ) := by
      rcases le_total 0 (y : ℝ) with hNonneg | hNonpos
      · exact oddReflection_of_nonneg hZero hNonneg
      · have h := oddReflection_neg_of_nonneg f (neg_nonneg.mpr hNonpos)
        simpa only [neg_neg, hFNeg, neg_neg] using h
    rw [hReflection]
    exact hRealVal _
  calc
    AddCircle.fourierCoeff U k = AddCircle.fourierCoeff H k := by rw [hEq]
    _ = _ := fourierCoeff_oddIntervalMap hF.continuousOn hZero hOne k

end Coelestis.Microstructure
