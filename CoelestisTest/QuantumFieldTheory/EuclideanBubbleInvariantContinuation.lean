import Coelestis.QuantumFieldTheory.EuclideanBubbleInvariantContinuation

open Coelestis.QuantumFieldTheory Complex Filter
open scoped Topology

/-- At zero external momentum the four-dimensional spacelike agreement
applies to masses 1 and 2 and regulator mass 3. -/
example :
    euclideanBubblePVAnalytic 1 2 3 0 =
      ((∫ ℓ, euclideanBubblePV 1 2 3 (0 : EuclideanSpace ℝ (Fin 4)) ℓ : ℝ) : ℂ) := by
  simpa using euclidean_bubble_pv_analytic_spacelike 1 2 3 (by norm_num) (by norm_num)
    (by norm_num) (0 : EuclideanSpace ℝ (Fin 4))

/-- With masses 1 and 2, the midpoint denominator at z = 8 + 4i is 1/2 − i.
The imaginary part uses only one quarter of the external width. -/
example : bubbleInvariantDenominator 1 2 (⟨8, 4⟩ : ℂ) (1 / 2) = (⟨1 / 2, -1⟩ : ℂ) := by
  apply Complex.ext <;>
    norm_num [bubbleInvariantDenominator, unequalBubbleDenominator, Complex.mul_re, Complex.mul_im]

/-- Below the first threshold both cut coefficients vanish, including for
these distinct positive masses. -/
example :
    Tendsto (fun ε : ℝ => euclideanBubblePVAnalytic 1 2 3 (⟨4, ε⟩ : ℂ) -
      euclideanBubblePVAnalytic 1 2 3 (⟨4, -ε⟩ : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have hReg : unequalBubbleDiscLimit 3 3 4 = 0 := by norm_num [unequalBubbleDiscLimit]
  have hPhysical : unequalBubbleDiscLimit 1 2 4 = 0 := by norm_num [unequalBubbleDiscLimit]
  have h := euclidean_bubble_pv_invariant_jump 1 2 3 4 (by norm_num) (by norm_num) (by norm_num)
  rwa [hReg, hPhysical, sub_self, mul_zero] at h
