import Coelestis.ContinuumMechanics.LinearBarotropicAcoustics

/-!
# FL-24 tests

For `P(ρ)=ρ²` at density three, the pressure variation of a perturbation
with amplitude two is twelve. A separate unit-speed example checks the
hypotheses and the wave equation for a nonconstant longitudinal disturbance.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics.Test

example : HasDerivAt (fun ε : ℝ => (3 + ε * 2) ^ 2) 12 0 := by
  have hp : HasDerivAt (fun ρ : ℝ => ρ ^ 2) 6 3 := by
    convert (hasDerivAt_id' (3 : ℝ)).pow 2 using 1
    norm_num
  convert
    barotropic_pressure_first_variation (fun ρ => ρ ^ 2) 3 2 hp.differentiableAt using 1
  rw [hp.deriv]
  norm_num

example (t x : ℝ) :
    deriv (fun s => deriv (fun a => a + x) s) t =
      deriv (id : ℝ → ℝ) 1 * deriv (deriv (fun b => t + b)) x := by
  apply linear_barotropic_acoustic_wave id 1 (fun t x => t + x) (fun t x => -(t + x))
  all_goals norm_num [deriv.neg, deriv_add_const, deriv_const_add]


-- ==== appended: R-FL18-19-24 (Claude Opus 5.5 medium, 2026-12-25) ====


/-! ### Three-dimensional form (FL-24.3); Claude Opus 5.5 medium

A unit-speed plane wave along the first axis, `r = t + x₀`, `v = (-(t + x₀), 0, 0)`,
satisfies the three-dimensional hypotheses with `P = id` and `ρ₀ = 1`. -/

example (t : ℝ) (x : Fin 3 → ℝ) :
    deriv (fun s => deriv (fun a => a + x 0) s) t =
      deriv (id : ℝ → ℝ) 1 *
        ∑ i, deriv (fun a => deriv (fun b => t + Function.update x i b 0) a) (x i) := by
  apply linear_barotropic_acoustic_wave_3d id 1 (fun t x => t + x 0)
    (fun t x i => if i = 0 then -(t + x 0) else 0) one_pos
  · intro t x
    simp [Fin.sum_univ_three, Function.update_apply, deriv_add_const]
  · intro t x i
    fin_cases i <;>
      simp [deriv_const_add]
  · intro t x i
    fin_cases i <;>
      simp [deriv_const_add]
  · intro t x i
    fin_cases i <;>
      simp [deriv_add_const]
  · intro t x i
    fin_cases i <;>
      simp [deriv_const_add, deriv_add_const]

-- ==== appended: R-POOL-3 (Claude Opus 5.5 medium, 2026-12-25) ====

/-- Known answer for the coordinate partial: ∂₀(y₀ y₁) = y₁. -/
example (x : Fin 3 → ℝ) : coordPartial (fun y => y 0 * y 1) 0 x = x 1 := by
  unfold coordPartial
  simp only [Function.update_self, Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide)]
  rw [deriv_mul_const_field, deriv_id'']
  ring

/-- Non-vacuity in three dimensions: ρ₀ = 1, P = id, r = t + x₀ and
v = (−(t + x₀), 0, 0) satisfy every hypothesis; both sides vanish. -/
example (t : ℝ) (x : Fin 3 → ℝ) :
    deriv (fun s => deriv (fun a => a + x 0) s) t =
      deriv (id : ℝ → ℝ) 1 * ∑ i, coordPartial (coordPartial (fun y => t + y 0) i) i x := by
  apply linear_barotropic_acoustic_wave_nd id 1 (fun s y => s + y 0)
    (fun s y i => if i = 0 then -(s + y 0) else 0) one_pos
  · intro s y
    simp [coordPartial, Function.update_apply, Fin.sum_univ_three]
  · intro s y i
    fin_cases i <;> simp [coordPartial]
  · intro s y i
    fin_cases i <;> simp [coordPartial]
  · intro s y i
    fin_cases i <;> simp [coordPartial]

end Coelestis.ContinuumMechanics.Test
