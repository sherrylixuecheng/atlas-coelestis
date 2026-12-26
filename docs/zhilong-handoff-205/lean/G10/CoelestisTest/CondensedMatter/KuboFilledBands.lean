import Coelestis.CondensedMatter.KuboFilledBands

/-!
# Tests for the filled-band response (CD-12)

Two levels at energies `-1`, `1` with `X = σx`, `Y = σy`; the lower-band curvature is
`-2 Im(X₀₁ Y₁₀) / 4 = -1/2`. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter.Test

open Matrix

/-- Known answer: the curvature of the lower level. -/
example : interbandCurvature (![-1, 1] : Fin 2 → ℝ) !![0, 1; 1, 0]
    !![0, -Complex.I; Complex.I, 0] 0 = -1 / 2 := by
  simp [interbandCurvature, Fin.sum_univ_two]
  norm_num

/-- Filling both levels gives zero total curvature. -/
example : ∑ n, interbandCurvature (![-1, 1] : Fin 2 → ℝ) !![0, 1; 1, 0]
    !![0, -Complex.I; Complex.I, 0] n = 0 := by
  simp [interbandCurvature, Fin.sum_univ_two]
  norm_num

end Coelestis.CondensedMatter.Test
