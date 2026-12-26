import Coelestis.AMOPhysics.FanoTransparentBackground

/-! AM-53 draft tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
open Complex
namespace Coelestis.AMOPhysics.Test

-- Known answer on resonance: a transparent background gives the unitarity value 4.
example : Complex.normSq (1 * ((((0 : ℝ) : ℂ) - I) / (((0 : ℝ) : ℂ) + I)) - 1) = 4 := by
  rw [fano_transparent_background_lorentzian]
  norm_num

-- The background B = −1 gives 4 ε²/(1 + ε²), an antiresonance at ε = 0.
example : Complex.normSq (-1 * ((((3 : ℝ) : ℂ) - I) / (((3 : ℝ) : ℂ) + I)) - 1) = 18 / 5 := by
  rw [fano_elastic_unnormalized_profile (-1) 3 (by simp)]
  norm_num

-- Non-vacuity of both directions of the zero criterion.
example : ∃ ε : ℝ, Complex.normSq (-1 * (((ε : ℂ) - I) / ((ε : ℂ) + I)) - 1) = 0 :=
  (fano_elastic_zero_iff (-1) (by simp)).mpr (by norm_num)

end Coelestis.AMOPhysics.Test
