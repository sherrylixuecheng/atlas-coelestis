import Coelestis.DefectsDiffusion.IsotopeEffect

/-! Non-vacuity and known-answer tests for the Schoen–Mullen isotope effect (DD-15). -/

namespace Coelestis.DefectsDiffusion

set_option autoImplicit false

private theorem sqrt_four_div_one : Real.sqrt (4 / 1 : ℝ) = 2 := by
  rw [show (4 / 1 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

-- Non-vacuity: masses 1 and 4, `H = 1`, `wα = 3`, `wβ = 2`, `ΔK = 1/2` and `C = 1` satisfy every
-- hypothesis together, including the linearised kinetic-energy relation.
example :
    (3 : ℝ) / 2 - 1 = (1 / 2 : ℝ) * (Real.sqrt (4 / 1) - 1) := by
  rw [sqrt_four_div_one]
  norm_num

-- Known answer: `fα = 1/4`, `fβ = 1/3`, `Dα = 3/4`, `Dβ = 2/3`, so `Dα / Dβ - 1 = 1/8`;
-- with `√(mβ / mα) - 1 = 1` the isotope effect is `fα · ΔK = 1/8`.
example :
    ((1 : ℝ) * (1 / (1 + 3)) * 3 / (1 * (1 / (1 + 2)) * 2) - 1) / (Real.sqrt (4 / 1) - 1) =
      1 / (1 + 3) * (1 / 2) := by
  exact isotopeEffect_eq_correlationFactor_mul_kineticFraction 1 1 3 2 (1 / (1 + 3))
    (1 / (1 + 2)) (1 * (1 / (1 + 3)) * 3) (1 * (1 / (1 + 2)) * 2) 1 4 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rfl rfl rfl rfl
    (by rw [sqrt_four_div_one]; norm_num)

-- The same value computed directly from the definitions.
example :
    ((1 : ℝ) * (1 / (1 + 3)) * 3 / (1 * (1 / (1 + 2)) * 2) - 1) / (Real.sqrt (4 / 1) - 1) =
      1 / 8 := by
  rw [sqrt_four_div_one]
  norm_num

-- Equal masses are excluded: the mass factor `√(mβ / mα) - 1` vanishes.
example : Real.sqrt ((5 : ℝ) / 5) - 1 = 0 := by
  rw [div_self (by norm_num : (5 : ℝ) ≠ 0), Real.sqrt_one]
  norm_num

-- The exact identity needs the tracer's own factor `fα`: here `fβ · ΔK = 1/6 ≠ 1/8`.
example : (1 : ℝ) / (1 + 2) * (1 / 2) ≠ 1 / 8 := by
  norm_num

end Coelestis.DefectsDiffusion
