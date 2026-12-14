import Coelestis.DefectsDiffusion.VacancySelfDiffusion

/-!
# Tests for DD-11 · Arrhenius form of vacancy self-diffusion

1. **The hypotheses can hold together**: fcc values `f = 0.78`, `a = 1`, `z = 12`, `ν = 1`, and two
   distinct temperatures `T₁ = 1`, `T₂ = 2` satisfy every hypothesis of the slope theorem.
2. **Known answer**: with zero entropies and enthalpies, the fcc diffusivity with `f = 1`, `a = 1`,
   `ν = 1` is `(1/6) · 12 = 2`.
3. **Known answer (geometric convention)**: for fcc with lattice parameter `a₀` the jump distance is
   `a₀/√2`, and `(1/6) f (a₀/√2)² · 12 · c_v w = f a₀² c_v w`.
4. **Known answer**: `Q = H_f + H_m`, e.g. `1 + 1/2 = 3/2`, and with `k = T = 1`, `H_f = H_m = 1`
   and zero entropies the Arrhenius factors multiply to `e^{−2}`.
-/

namespace Coelestis.DefectsDiffusion.Test

open Coelestis.DefectsDiffusion

/-- Test 1: the hypotheses of `arrheniusSlope_vacancySelfDiffusivity` hold together, and its
conclusion is then available. -/
example : (0 : ℝ) < 0.78 ∧ (1 : ℝ) ≠ 0 ∧ 0 < (12 : ℕ) ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≠ 2 :=
  ⟨by norm_num, one_ne_zero, by norm_num, one_pos, by norm_num⟩

example (kB Sf Hf Sm Hm : ℝ) :
    (Real.log (vacancySelfDiffusivity 0.78 1 12 1 kB 1 Sf Hf Sm Hm) -
        Real.log (vacancySelfDiffusivity 0.78 1 12 1 kB 2 Sf Hf Sm Hm)) / ((1 : ℝ)⁻¹ - (2 : ℝ)⁻¹) =
      -(vacancyActivationEnergy Hf Hm / kB) :=
  arrheniusSlope_vacancySelfDiffusivity kB Sf Hf Sm Hm (by norm_num) one_ne_zero (by norm_num)
    one_pos (by norm_num)

/-- Test 2: fcc, unit factors and zero energies give `D = 2`. -/
example (kB T : ℝ) : vacancySelfDiffusivity 1 1 12 1 kB T 0 0 0 0 = 2 := by
  simp [vacancySelfDiffusivity, arrheniusVacancyFraction, vacancyExchangeRate]
  norm_num

/-- The prefactor for the same data is also `2`. -/
example (kB : ℝ) : vacancyDiffusionPrefactor 1 1 12 1 kB 0 0 = 2 := by
  simp [vacancyDiffusionPrefactor]
  norm_num

/-- Test 3: with jump distance `a₀/√2` and `z = 12`, `D = f a₀² c_v w`. -/
example (f a₀ ν kB T Sf Hf Sm Hm : ℝ) :
    vacancySelfDiffusivity f (a₀ / Real.sqrt 2) 12 ν kB T Sf Hf Sm Hm =
      f * a₀ ^ 2 * arrheniusVacancyFraction kB T Sf Hf * vacancyExchangeRate kB T ν Sm Hm := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [vacancySelfDiffusivity, div_pow, hsq]
  push_cast
  ring

/-- Test 4: the activation energy adds formation and migration enthalpies. -/
example : vacancyActivationEnergy 1 (1 / 2) = 3 / 2 := by
  norm_num [vacancyActivationEnergy]

/-- With `k = T = 1`, `H_f = H_m = 1` and zero entropies, `c_v w = e^{−2}`. -/
example : arrheniusVacancyFraction 1 1 0 1 * vacancyExchangeRate 1 1 1 0 1 = Real.exp (-2) := by
  simp only [arrheniusVacancyFraction, vacancyExchangeRate, zero_div, Real.exp_zero]
  rw [show (-2 : ℝ) = -1 / (1 * 1) + -1 / (1 * 1) by norm_num, Real.exp_add]
  ring

end Coelestis.DefectsDiffusion.Test
