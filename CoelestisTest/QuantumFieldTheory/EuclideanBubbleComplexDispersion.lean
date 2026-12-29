import Coelestis.QuantumFieldTheory.EuclideanBubbleComplexDispersion

/-! Unequal masses one and two give threshold nine. At invariant i the
dispersion integral is absolutely integrable and has the stated derivative.
A nonzero kernel value at invariant −1 checks the subtraction sign and
spectral normalization independently of the continuation theorem. -/

set_option autoImplicit false

open Complex MeasureTheory Set

namespace CoelestisTest.QuantumFieldTheory

open Coelestis.QuantumFieldTheory

private theorem imaginary_off_cut : Complex.I ∈ unequalBubbleDispersionDomain 1 2 :=
  Or.inr (by simp)

example : IntegrableOn (unequalBubbleComplexDispersionKernel 1 2 Complex.I) (Ioi ((1 + 2 : ℝ) ^ 2)) :=
  (unequal_bubble_complex_dispersion_hasDerivAt 1 2 (by norm_num) (by norm_num) imaginary_off_cut).1

example : euclideanBubbleZeroSubtracted 1 2 Complex.I = unequalBubbleComplexDispersion 1 2 Complex.I :=
  euclidean_bubble_once_subtracted_dispersion_cutPlane 1 2 (by norm_num) (by norm_num) imaginary_off_cut

example : unequalBubbleComplexDispersionKernel 1 2 (-1 : ℂ) 16 =
    -(Real.sqrt 105 : ℂ) / 4352 := by
  norm_num [unequalBubbleComplexDispersionKernel, unequalBubbleCutWeight, unequalBubbleKallen,
    Complex.ofReal_div]
  <;> ring

end CoelestisTest.QuantumFieldTheory
