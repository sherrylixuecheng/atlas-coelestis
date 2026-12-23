import Coelestis.SpecialRelativity.MandelstamVariables

/-!
# Tests for the SR-13 supplement · Mandelstam variables

Units with `c = 1`. Elastic scattering of two particles of mass `3` in the centre-of-momentum
frame through 90°: `p_a = (5; 4, 0, 0)`, `p_b = (5; −4, 0, 0)`, `p_c = (5; 0, 4, 0)`,
`p_d = (5; 0, −4, 0)`.

1. **The hypotheses can hold together**: momentum is conserved and all four are on shell, so
   `mandelstam_sum` and `mandelstam_crossed` apply.
2. **Known answers**: `s = 10² = 100`, `t = −(4² + 4²) = −32`, `u = −32`, and
   `s + t + u = 36 = 4 · 3²`.
-/

namespace Coelestis.SpecialRelativity.MandelstamTest

open Coelestis.SpecialRelativity Lorentz.Vector

private def pa : Lorentz.Vector 3 := ⟨fun μ => Sum.elim (fun _ => 5) ![4, 0, 0] μ⟩
private def pb : Lorentz.Vector 3 := ⟨fun μ => Sum.elim (fun _ => 5) ![-4, 0, 0] μ⟩
private def pc : Lorentz.Vector 3 := ⟨fun μ => Sum.elim (fun _ => 5) ![0, 4, 0] μ⟩
private def pd : Lorentz.Vector 3 := ⟨fun μ => Sum.elim (fun _ => 5) ![0, -4, 0] μ⟩

private theorem conservation : pa + pb = pc + pd := by
  ext μ
  rcases μ with _ | i
  · simp [pa, pb, pc, pd]
  · fin_cases i <;> simp [pa, pb, pc, pd]

private theorem shell_a : ⟪pa, pa⟫ₘ = 3 ^ 2 * 1 ^ 2 := by
  rw [minkowskiProduct_toCoord, Fin.sum_univ_three]; simp [pa]; norm_num
private theorem shell_b : ⟪pb, pb⟫ₘ = 3 ^ 2 * 1 ^ 2 := by
  rw [minkowskiProduct_toCoord, Fin.sum_univ_three]; simp [pb]; norm_num
private theorem shell_c : ⟪pc, pc⟫ₘ = 3 ^ 2 * 1 ^ 2 := by
  rw [minkowskiProduct_toCoord, Fin.sum_univ_three]; simp [pc]; norm_num
private theorem shell_d : ⟪pd, pd⟫ₘ = 3 ^ 2 * 1 ^ 2 := by
  rw [minkowskiProduct_toCoord, Fin.sum_univ_three]; simp [pd]; norm_num

/-- Non-vacuity: all hypotheses of the sum rule hold together. -/
example : mandelstamS pa pb + mandelstamT pa pc + mandelstamU pa pd =
    (3 ^ 2 + 3 ^ 2 + 3 ^ 2 + 3 ^ 2) * 1 ^ 2 :=
  mandelstam_sum conservation shell_a shell_b shell_c shell_d

/-- Known answer: `s = 100`. -/
private theorem s_value : mandelstamS pa pb = 100 := by
  rw [mandelstamS, minkowskiProduct_toCoord, Fin.sum_univ_three]; simp [pa, pb]; norm_num

/-- Known answer: `t = −32`. -/
private theorem t_value : mandelstamT pa pc = -32 := by
  rw [mandelstamT, minkowskiProduct_toCoord, Fin.sum_univ_three]; simp [pa, pc]; norm_num

/-- Known answer: `u = −32`. -/
private theorem u_value : mandelstamU pa pd = -32 := by
  rw [mandelstamU, minkowskiProduct_toCoord, Fin.sum_univ_three]; simp [pa, pd]; norm_num

/-- The sum rule checked against the direct values: `100 − 32 − 32 = 36 = 4 · 3²`. -/
example : mandelstamS pa pb + mandelstamT pa pc + mandelstamU pa pd = 36 := by
  rw [s_value, t_value, u_value]; norm_num

end Coelestis.SpecialRelativity.MandelstamTest
