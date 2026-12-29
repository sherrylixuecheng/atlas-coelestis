import Coelestis.CondensedMatter.FermiGasFixedNumber
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Coelestis.CondensedMatter

example : fermiOccupation 1 1 2 = 1 / 2 := by norm_num [fermiOccupation]

example : fermiThermalMoment (fun _ : Unit => 1) 1 2 2 = 0 := by
  norm_num [fermiThermalMoment]

-- Symmetric levels keep the mean number equal to one at every temperature.
private theorem pair_occupation (t : ℝ) :
    fermiOccupation 1 0 t + fermiOccupation (-1) 0 t = 1 := by
  simp only [fermiOccupation, sub_zero]
  rw [show (-1 : ℝ) / t = -(1 / t) by ring, Real.exp_neg]
  field_simp
  ring

private theorem pair_number (t : ℝ) :
    (∑ i : Fin 2, fermiOccupation ((![1, -1] : Fin 2 → ℝ) i) 0 t) = 1 := by
  simpa [Fin.sum_univ_two] using pair_occupation t

private theorem pair_number_stationary :
    HasDerivAt (fun t => ∑ i : Fin 2, fermiOccupation ((![1, -1] : Fin 2 → ℝ) i) 0 t)
      0 1 := by
  have heq : (fun t => ∑ i : Fin 2, fermiOccupation ((![1, -1] : Fin 2 → ℝ) i) 0 t)
      = fun _ => 1 := funext pair_number
  rw [heq]
  exact hasDerivAt_const _ _

private theorem pair_moment :
    fermiThermalMoment (![1, -1] : Fin 2 → ℝ) 0 1 0 ≠ 0 := by
  simp [fermiThermalMoment, fermiThermalWeight, Fin.sum_univ_two]
  positivity

-- The symmetric pair has heat capacity 2 e / (1 + e)^2 at T = 1.
example : HasDerivAt (fun t => ∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i *
    fermiOccupation ((![1, -1] : Fin 2 → ℝ) i) 0 t)
    (2 * Real.exp 1 / (1 + Real.exp 1)^2) 1 := by
  have h := fermi_fixed_number_heat_capacity (![1, -1] : Fin 2 → ℝ) (μ := fun _ => 0)
    (T := 1) (μdot := 0) (by norm_num) (hasDerivAt_const _ _) pair_moment pair_number_stationary
  convert h using 1
  simp [fermiThermalMoment, fermiThermalWeight, Fin.sum_univ_two, Real.exp_neg]
  field_simp
  ring

-- ==== appended: R-AM01-CD02-CD03 (Claude Opus 5.5 medium, 2026-12-25) ====

/-- Known answer: the fixed number `N = (2/3) A E_F^{3/2}` is the count of states of the filled
Fermi sphere, `∫₀^{E_F} A √ε dε`, here with `A = 2` and `E_F = k_B T_F = 3 · 1`. -/
example : ∫ ε in (0 : ℝ)..3, (2 : ℝ) * ε ^ (1 / 2 : ℝ) =
    (2 : ℝ) * (2 / 3) * ((3 : ℝ) * 1) ^ (3 / 2 : ℝ) := by
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
  norm_num
  ring

/-- Non-vacuity: with `A = k_B = T_F = 1` a fixed-number chemical potential exists for every
`T > 0` (`freeGas_fixedNumber_exists`), and `sommerfeld_heat_capacity` applies to it. -/
example : ∃ μ : ℝ → ℝ,
    (∀ T > 0, freeGasNumber 1 1 T (μ T) = 1 * (2 / 3) * (1 * 1) ^ (3 / 2 : ℝ)) ∧
    Filter.Tendsto (fun T => deriv (fun t => freeGasEnergy 1 1 t (μ t)) T /
        (1 * (2 / 3) * (1 * 1) ^ (3 / 2 : ℝ) * (Real.pi ^ 2 / 2 * 1 * T / 1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hex := freeGas_fixedNumber_exists 1 1 1 one_pos one_pos one_pos
  classical
  let μ : ℝ → ℝ := fun T => if hT : T > 0 then Classical.choose (hex T hT) else 0
  have hμ : ∀ T > 0, freeGasNumber 1 1 T (μ T) = 1 * (2 / 3) * (1 * 1) ^ (3 / 2 : ℝ) := by
    intro T hT
    simp only [μ, gt_iff_lt, hT, ↓reduceDIte]
    exact Classical.choose_spec (hex T hT)
  exact ⟨μ, hμ, (sommerfeld_heat_capacity 1 1 1 one_pos one_pos one_pos μ hμ).2⟩
