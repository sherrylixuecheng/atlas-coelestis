import Coelestis.RateTheory.InstantonBarrierSaddle

/-!
# RT-13 · Im F rate with the barrier contribution from the action: checks

Witness: the asymmetric double well `f(x) = 3x⁴ + 2x³ − 3x²`, with `f′ = 6x(2x − 1)(x + 1)`.
Its global minimum is `x₀ = −1` (`f = −2`, `f″ = 18`), the barrier critical point is `x_b = 0`
(`f = 0`, `f″ = −6`), and the other well at `x = 1/2` is higher (`f = −5/16`). The entire
continuation `F(z) = 3z⁴ + 2z³ − 3z²` on the rotated line is `F(−it) = 3t⁴ + 3t² + 2i t³`, so its
imaginary part is not zero and the integrand oscillates. The rate theorem then gives
`Γ ~ √3 e^{−2/ħ}`, with the barrier height `2` and both curvatures read off from `f`.

Known answers: the contour contribution of the quadratic model with `Sb = 0`, `κ = −2π`,
`x_b = 5`, `ħ = 1` is `−i/2`; and `F(−it)` has the real and imaginary parts above.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Real Set

namespace Coelestis.RateTheory.Test

/-- The asymmetric double-well action. -/
def dwF (z : ℂ) : ℂ := 3 * z ^ 4 + 2 * z ^ 3 - 3 * z ^ 2

/-- Its real restriction. -/
def dwf (x : ℝ) : ℝ := 3 * x ^ 4 + 2 * x ^ 3 - 3 * x ^ 2

theorem dwf_hasDerivAt (x : ℝ) :
    HasDerivAt dwf (12 * x ^ 3 + 6 * x ^ 2 - 6 * x) x := by
  have h := (((hasDerivAt_pow 4 x).const_mul 3).add ((hasDerivAt_pow 3 x).const_mul 2)).sub
    ((hasDerivAt_pow 2 x).const_mul 3)
  convert h using 1
  · funext y; simp only [dwf, Pi.add_apply, Pi.sub_apply]
  · norm_num; ring

theorem dwf'_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => 12 * y ^ 3 + 6 * y ^ 2 - 6 * y) (36 * x ^ 2 + 12 * x - 6) x := by
  have h := (((hasDerivAt_pow 3 x).const_mul 12).add ((hasDerivAt_pow 2 x).const_mul 6)).sub
    ((hasDerivAt_id x).const_mul 6)
  convert h using 1
  · funext y; simp
  · push_cast; ring

theorem dwF_hasDerivAt (z : ℂ) :
    HasDerivAt dwF (12 * z ^ 3 + 6 * z ^ 2 - 6 * z) z := by
  have h := (((hasDerivAt_pow 4 z).const_mul 3).add ((hasDerivAt_pow 3 z).const_mul 2)).sub
    ((hasDerivAt_pow 2 z).const_mul 3)
  convert h using 1
  · funext y; simp only [dwF, Pi.add_apply, Pi.sub_apply]
  · norm_num; ring

theorem dwF_ext (x : ℝ) : dwF x = dwf x := by
  simp only [dwF, dwf]; push_cast; ring

/-- `f(x) − f(−1) = (x + 1)² (3x² − 4x + 2) ≥ (2/3)(x + 1)²`. -/
theorem dwf_lower (x : ℝ) : 2 / 3 * (x - -1) ^ 2 ≤ dwf x - dwf (-1) := by
  have hFact : dwf x - dwf (-1) = (x + 1) ^ 2 * (3 * x ^ 2 - 4 * x + 2) := by
    simp only [dwf]; ring
  rw [hFact]
  have hq : 2 / 3 ≤ 3 * x ^ 2 - 4 * x + 2 := by nlinarith [sq_nonneg (x - 2 / 3)]
  have hs : 0 ≤ (x + 1) ^ 2 := sq_nonneg _
  have : (x - -1) ^ 2 = (x + 1) ^ 2 := by ring
  rw [this]
  nlinarith

theorem dwf_sep : ∀ δ > 0, ∃ η > 0, ∀ x : ℝ, δ ≤ |x - -1| → dwf (-1) + η ≤ dwf x := by
  intro δ hδ
  refine ⟨2 / 3 * δ ^ 2, by positivity, fun x hx => ?_⟩
  have hSq : δ ^ 2 ≤ (x - -1) ^ 2 := by
    rw [← sq_abs (x - -1)]; exact pow_le_pow_left₀ hδ.le hx 2
  linarith [dwf_lower x]

theorem dwf_int : Integrable (fun x : ℝ => Real.exp (-(dwf x - dwf (-1)))) := by
  have hG : Integrable (fun x : ℝ => Real.exp (-(2 / 3) * (x + 1) ^ 2)) :=
    (integrable_exp_neg_mul_sq (b := 2 / 3) (by norm_num)).comp_add_right 1
  refine hG.mono' (by simp only [dwf]; fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.2
  have := dwf_lower x
  have h : (x - -1) ^ 2 = (x + 1) ^ 2 := by ring
  rw [h] at this
  linarith

/-- Known answer: on the rotated line, `F(−it) = (3t⁴ + 3t²) + i (2t³)`. -/
theorem dwF_rotated (t : ℝ) :
    dwF ((0 : ℝ) - Complex.I * t) = ((3 * t ^ 4 + 3 * t ^ 2 : ℝ) : ℂ) +
      ((2 * t ^ 3 : ℝ) : ℂ) * Complex.I := by
  simp only [dwF, Complex.ofReal_zero, zero_sub]
  push_cast
  linear_combination (3 * (t : ℂ) ^ 4 * (Complex.I ^ 2 - 1) - 2 * (t : ℂ) ^ 3 * Complex.I -
    3 * (t : ℂ) ^ 2) * Complex.I_sq

theorem dwF_rotated_re (t : ℝ) :
    (dwF ((0 : ℝ) - Complex.I * t)).re = 3 * t ^ 4 + 3 * t ^ 2 := by
  rw [dwF_rotated]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]
  ring

/-- The imaginary part along the line is not zero: the integrand genuinely oscillates. -/
example : (dwF ((0 : ℝ) - Complex.I * (1 : ℝ))).im = 2 := by
  rw [dwF_rotated]; simp

theorem dwF_sepC : ∀ δ > 0, ∃ η > 0, ∀ t : ℝ, δ ≤ |t| →
    dwf 0 + η ≤ (dwF ((0 : ℝ) - Complex.I * t)).re := by
  intro δ hδ
  refine ⟨3 * δ ^ 2, by positivity, fun t ht => ?_⟩
  rw [dwF_rotated_re]
  have hSq : δ ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ hδ.le ht 2
  have h0 : dwf 0 = 0 := by simp [dwf]
  rw [h0]
  nlinarith [sq_nonneg (t ^ 2)]

theorem dwF_intC : Integrable (fun t : ℝ =>
    Real.exp (-((dwF ((0 : ℝ) - Complex.I * t)).re - dwf 0))) := by
  have hG : Integrable (fun t : ℝ => Real.exp (-3 * t ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  refine hG.mono' ?_ (Eventually.of_forall fun t => ?_)
  · have hC : Continuous fun t : ℝ => Real.exp (-((3 * t ^ 4 + 3 * t ^ 2) - dwf 0)) := by
      fun_prop
    refine hC.aestronglyMeasurable.congr (Eventually.of_forall fun t => ?_)
    simp only [dwF_rotated_re]
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), dwF_rotated_re]
    apply Real.exp_le_exp.2
    have h0 : dwf 0 = 0 := by simp [dwf]
    rw [h0]
    nlinarith [sq_nonneg (t ^ 2)]

/-- **Witness of the rate theorem** for the asymmetric double well: `Γ ~ √3 e^{−2/ħ}`, with
`f₂ = 18`, `κ = −6` and barrier height `f(0) − f(−1) = 2`. -/
theorem doubleWell_contour_rate :
    Tendsto (fun ħ => contourImFreeEnergyRate dwf dwF 0 ħ /
      (Real.sqrt (18 / (-(-6))) * Real.exp (-(dwf 0 - dwf (-1)) / ħ))) (𝓝[>] 0) (𝓝 1) := by
  have h18 : HasDerivAt (fun y : ℝ => 12 * y ^ 3 + 6 * y ^ 2 - 6 * y) 18 (-1) := by
    convert dwf'_hasDerivAt (-1) using 1; norm_num
  have h6 : HasDerivAt (fun y : ℝ => 12 * y ^ 3 + 6 * y ^ 2 - 6 * y) (-6) 0 := by
    convert dwf'_hasDerivAt 0 using 1; norm_num
  have hF'Diff : DifferentiableAt ℂ (fun z : ℂ => 12 * z ^ 3 + 6 * z ^ 2 - 6 * z)
      ((0 : ℝ) : ℂ) := by fun_prop
  exact contourImFreeEnergyRate_asymptotic dwf (fun y => 12 * y ^ 3 + 6 * y ^ 2 - 6 * y) dwF
    (fun z => 12 * z ^ 3 + 6 * z ^ 2 - 6 * z) (-1) 18 0 (-6) dwf_hasDerivAt h18 (by norm_num)
    dwf_sep dwf_int h6 (by norm_num) (by norm_num) dwF_ext dwF_hasDerivAt hF'Diff dwF_sepC
    dwF_intC

/-- Known answer: the prefactor and exponent of the witness are `√3` and `e^{−2/ħ}`. -/
example (ħ : ℝ) :
    Real.sqrt (18 / (-(-6))) * Real.exp (-(dwf 0 - dwf (-1)) / ħ) =
      Real.sqrt 3 * Real.exp (-2 / ħ) := by
  norm_num [dwf]

/-- Known answer: the contour contribution of the quadratic model `Sb = 0`, `κ = −2π`,
`x_b = 5` at `ħ = 1` is `−i/2`. -/
example : contourBarrierContribution (fun z => ((0 : ℝ) : ℂ) + ((-(2 * π) : ℝ) : ℂ) *
    (z - ((5 : ℝ) : ℂ)) ^ 2 / 2) 5 1 = -Complex.I / 2 := by
  rw [contourBarrierContribution_quadratic, rotatedBarrierContribution_eq 0 _ 1 one_pos]
  have hArg : 2 * π * 1 / -(-(2 * π)) = 1 := by field_simp
  rw [hArg, Real.sqrt_one]
  simp
  ring

end Coelestis.RateTheory.Test
