import Coelestis.RateTheory.SemiclassicalInstanton
import Mathlib.Tactic.NormNum

/-!
# RT-13 · Finite instanton Gaussian checks

For one mode with curvature `2π` and `ℏ = 1`, the Gaussian integral is 1.
Two reactant modes of curvature `π` give a Gaussian integral of 2. With action
difference 2 and normalization 3, the rate is `(3/2) exp(-2)`.
-/

namespace Coelestis.RateTheory.Test

example : instantonGaussianIntegral 1 (fun _ : Fin 1 ↦ 2 * Real.pi) = 1 := by
  rw [instantonGaussianIntegral_eq _ _ (by norm_num) (fun _ ↦ by positivity)]
  simp [Real.pi_ne_zero]

example :
    ∃ rate : ℝ, rate = 3 *
      (instantonGaussianIntegral 1 (fun _ : Fin 1 ↦ 2 * Real.pi) /
        instantonGaussianIntegral 1 (fun _ : Fin 2 ↦ Real.pi)) * Real.exp (-2) ∧
      rate = 3 / 2 * Real.exp (-2) := by
  refine ⟨_, rfl, ?_⟩
  have hOne : (0 : ℝ) < 1 := by norm_num
  have hRate := semiclassicalInstantonRate_eq 1 2 3 _ (fun _ : Fin 1 ↦ 2 * Real.pi)
    (fun _ : Fin 2 ↦ Real.pi) hOne (fun _ ↦ by positivity) (fun _ ↦ Real.pi_pos) rfl
  rw [show (-2 : ℝ) = -2 / 1 by norm_num, hRate]
  simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ, mul_one, pow_one,
    div_one, div_self (by positivity : 2 * Real.pi ≠ 0), Real.sqrt_one]
  have hRatio : (2 * Real.pi) ^ 2 / Real.pi ^ 2 = 4 := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hRatio, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num) |>.2 (show (4 : ℝ) = 2 ^ 2 by norm_num)]
  ring

end Coelestis.RateTheory.Test
