import Coelestis.QuantumFieldTheory.EuclideanBubbleDispersion

set_option autoImplicit false

open Complex MeasureTheory Set

namespace CoelestisTest.QuantumFieldTheory

open Coelestis.QuantumFieldTheory

-- The unequal-mass negative-parameter interval at invariant 10 has length 3/10.
example : (volume.restrict (Icc (0 : ℝ) 1)).real
    {x | unequalBubbleDenominator 1 2 10 x < 0} = 3 / 10 := by
  have hK : unequalBubbleKallen 10 (1 ^ 2) (2 ^ 2) = 9 := by
    norm_num [unequalBubbleKallen]
  have hsqrt : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  rw [(unequal_bubble_cut_weight_measure 1 2 10 (by norm_num) (by norm_num)).1,
    unequalBubbleCutWeight, ite_eq_left (show (1 + 2 : ℝ) ^ 2 < 10 by norm_num), hK, hsqrt]

-- The same unequal masses give an absolutely integrable representation at z = −1.
example :
    IntegrableOn (fun w : ℝ => unequalBubbleCutWeight 1 2 w * (1 / (w * (w + 1)))) (Ioi 9) ∧
    euclideanBubbleZeroSubtracted 1 2 (-1 : ℂ) =
      -((Real.pi : ℂ) ^ 2 *
        ((∫ w in Ioi (9 : ℝ), unequalBubbleCutWeight 1 2 w * (1 / (w * (w + 1))) : ℝ) : ℂ)) := by
  have h := euclidean_bubble_spacelike_once_subtracted_dispersion 1 2 1
    (by norm_num) (by norm_num) (by norm_num)
  have hThreshold : (1 + 2 : ℝ) ^ 2 = 9 := by norm_num
  simpa only [hThreshold, Complex.ofReal_neg, Complex.ofReal_one] using h

-- At the subtraction point the spectral kernel and the bubble both vanish.
example : euclideanBubbleZeroSubtracted 1 2 0 = 0 := by
  simp [euclideanBubbleZeroSubtracted]

end CoelestisTest.QuantumFieldTheory
