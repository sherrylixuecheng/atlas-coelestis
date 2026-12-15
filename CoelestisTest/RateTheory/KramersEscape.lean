import Coelestis.RateTheory.KramersEscape

/-!
# RT-08 · Kramers escape rate tests

At barrier frequency `2` and friction `3` the growing mode has frequency `1`,
because `1(1 + 3) = 2²`. Its transmission factor is `1/2`. The test uses a
positive barrier height and finite positive inverse thermal energy.
-/

namespace Coelestis.RateTheory.Test

open Filter Topology

example : (0 : ℝ) < 2 ∧ (0 : ℝ) ≤ 3 ∧ (0 : ℝ) < 1 ∧ 1 * (1 + 3) = (2 : ℝ) ^ 2 := by
  norm_num

/-- Compute the frequency directly from its definition. -/
example : kramersReactiveFrequency 2 3 = 1 := by
  have hSqrt : Real.sqrt ((3 / 2) ^ 2 + 2 ^ 2 : ℝ) = 5 / 2 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  rw [kramersReactiveFrequency, hSqrt]
  norm_num

example : kramersEscapeRate 2 2 3 1 1 = (1 / 2) * kramersThermalRate 2 1 1 := by
  symm
  apply kramersEscapeRate_eq_of_flux 2 2 3 1 1 1 _ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hSqrt : Real.sqrt (1 / (1 + 3) : ℝ) = 1 / 2 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  rw [hSqrt]

example : Tendsto (fun γ => γ * kramersEscapeRate 2 2 γ 1 1) atTop
    (𝓝 (2 * kramersThermalRate 2 1 1)) :=
  kramersEscapeRate_overdamped 2 2 1 1 (by norm_num)

end Coelestis.RateTheory.Test
