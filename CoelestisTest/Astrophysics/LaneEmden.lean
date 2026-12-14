import Coelestis.Astrophysics.LaneEmden

/-!
# Tests for AC-01 · Lane–Emden equation and its exact solutions

Non-vacuity: each solution satisfies the hypothesis `IsLaneEmdenSolution` of the general
theorems, which are then instantiated. Known answers: `θ₀(3) = −1/2`, `θ₅(3) = 1/2`,
`θ₁(π/2) = 2/π`. The definition is not trivially satisfied: the constant `θ = 1` is not an
`n = 0` solution.
-/

namespace Coelestis.Astrophysics.Test

open Real Coelestis.Astrophysics

/-- The general equation form applied to the `n = 0` solution at `ξ = 1`. -/
example : deriv (deriv laneEmden0) 1 + 2 / 1 * deriv laneEmden0 1 + laneEmden0 1 ^ 0 = 0 :=
  laneEmden0_isSolution.ode one_pos

/-- The divergence form applied to the `n = 5` solution at `ξ = 1`. -/
example : HasDerivAt (fun x => x ^ 2 * deriv laneEmden5 x) (-(1 ^ 2 * laneEmden5 1 ^ 5)) 1 :=
  laneEmden5_isSolution.divergence_form one_pos

/-- Known values of the explicit solutions. -/
example : laneEmden0 3 = -1 / 2 ∧ laneEmden5 3 = 1 / 2 ∧ sinc (π / 2) = 2 / π := by
  refine ⟨by norm_num [laneEmden0], ?_, ?_⟩
  · rw [laneEmden5, show (1 : ℝ) + 3 ^ 2 / 3 = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  · rw [sinc_of_ne_zero (by positivity), sin_pi_div_two]
    field_simp

/-- The constant `θ = 1` is not a Lane–Emden solution of index `0`. -/
example : ¬ IsLaneEmdenSolution 0 (fun _ => 1) := by
  rintro ⟨-, -, h⟩
  have h1 := (h 1 one_pos).2
  have hconst : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by
    funext x; simp
  rw [hconst] at h1
  have := h1.unique (hasDerivAt_const 1 (0 : ℝ))
  norm_num at this

end Coelestis.Astrophysics.Test
