import Coelestis.ChemicalEngineering.GraetzRadialGreenInverse

set_option autoImplicit false

open Coelestis.ChemicalEngineering

example : graetzRadialGreen (fun _ => 1) 1 = 0 ∧
    deriv (graetzRadialGreen (fun _ => 1)) 0 = 0 := by
  have h := graetz_radial_green_solves (fun _ => 1) continuous_const
  exact ⟨h.1, h.2.1⟩

-- Uniform source f ≡ 1: accumulation r²/2 - r⁴/4 and centre value
-- G(0) = ∫₀¹ (s/2 - s³/4) ds = 1/4 - 1/16 = 3/16 (hand-computed).
private theorem accum_one (s : ℝ) :
    graetzRadialAccumulation (fun _ => 1) s = s ^ 2 / 2 - s ^ 4 / 4 := by
  simp only [graetzRadialAccumulation, graetzRadialWeight, mul_one]
  rw [show (fun x : ℝ => x * (1 - x ^ 2)) = fun x => x - x ^ 3 by funext x; ring]
  rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [integral_pow]
  ring

example : graetzRadialGreen (fun _ => 1) 0 = 3 / 16 := by
  simp only [graetzRadialGreen, accum_one]
  rw [show (fun s : ℝ => (s ^ 2 / 2 - s ^ 4 / 4) / s) = fun s => s / 2 - s ^ 3 / 4 by
    funext s
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · field_simp]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [intervalIntegral.integral_div, integral_pow]
  norm_num
