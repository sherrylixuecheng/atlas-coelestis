import Coelestis.SoftMatter.AlexanderDeGennesBrush

/-!
# Tests for the Alexander–de Gennes brush

1. **Non-vacuity**: `N = 1`, `a = 1`, `σ = 2` are positive; then `h* = 1`.
2. **Known answers**: `F(h) = h² + 2/h` has `F(1) = 3`, `F(2) = 5`, `F(1/2) = 17/4`; `h*³ = 1`;
   `N = 3` triples the height.
-/

namespace Coelestis.SoftMatter.Test

open Coelestis.SoftMatter

example : brushHeight 1 1 2 = 1 := by norm_num [brushHeight]

example : brushFreeEnergy 1 1 2 1 = 3 ∧ brushFreeEnergy 1 1 2 2 = 5 ∧
    brushFreeEnergy 1 1 2 (1 / 2) = 17 / 4 := by
  norm_num [brushFreeEnergy]

example : brushHeight 1 1 2 ^ 3 = 1 ^ 3 * 2 * 1 ^ 5 / 2 :=
  brushHeight_cube (by norm_num) (by norm_num)

example : brushHeight 3 1 2 = 3 := by
  rw [show (3 : ℝ) = 3 * 1 by norm_num, brushHeight_smul_length]; norm_num [brushHeight]

/-- The minimum over positive heights is `F(h*) = 3`. -/
example (h : ℝ) (hh : 0 < h) : 3 ≤ brushFreeEnergy 1 1 2 h := by
  have := brushFreeEnergy_isMinOn (N := 1) (a := 1) (σ := 2) (by norm_num) (by norm_num)
    (by norm_num) hh
  norm_num [brushHeight, brushFreeEnergy] at this ⊢
  linarith

end Coelestis.SoftMatter.Test
