import Coelestis.QuantumFieldTheory.GellMannLowExactEndpointCounterexample

/-! QF-85. The two-coordinate family gives a positive-rate witness and an
off-endpoint check of the sign in the affine state. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example :
    HasDerivAt (gellMannLowEndpointAffineState 1) (gellMannLowEndpointAffineDerivative 1) 1 ∧
    Complex.I • gellMannLowEndpointAffineDerivative 1 =
      gellMannLowEndpointSwap (gellMannLowEndpointAffineState 1 1) := by
  have hShift : HasDerivAt (fun g : ℝ => g - 1) 1 1 :=
    (hasDerivAt_id (1 : ℝ)).sub_const 1
  have hSecond := hShift.smul_const (-Complex.I)
  constructor
  · change HasDerivAt (fun g : ℝ => ((1 : ℂ), (g - 1) • (-Complex.I / ((1 : ℝ) : ℂ))))
      (0, -Complex.I / ((1 : ℝ) : ℂ)) 1
    simpa only [Complex.ofReal_one, div_one, one_smul] using
      (hasDerivAt_const (1 : ℝ) (1 : ℂ)).prodMk hSecond
  · ext
    · simp [gellMannLowEndpointAffineDerivative, gellMannLowEndpointSwap,
        gellMannLowEndpointAffineState]
    · change Complex.I * (-Complex.I / ((1 : ℝ) : ℂ)) = 1
      simp only [Complex.ofReal_one, div_one, mul_neg, ← pow_two, Complex.I_sq, neg_neg]

example : gellMannLowEndpointAffineState 1 2 = (1, -Complex.I) := by
  have hShift : (2 : ℝ) - 1 = 1 := by norm_num
  simp only [gellMannLowEndpointAffineState, hShift, Complex.ofReal_one, div_one, one_smul]

end Coelestis.QuantumFieldTheory
