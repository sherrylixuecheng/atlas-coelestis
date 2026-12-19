import Coelestis.MaterialsResponse.BlochWallEnergyBound

/-! A smooth rotation from zero to π gives the full wall boundary term. -/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

example : (4 : ℝ) ≤ ∫ x in (0 : ℝ)..Real.pi, 1 + Real.sin x ^ 2 := by
  have h := blochWall_interval_lower_bound id (fun _ => 1) 1 1 0 Real.pi
    Real.pi_pos.le hasDerivAt_id continuous_const
  norm_num [id, Real.cos_pi] at h ⊢
  exact h

-- α = κ = 1 gives unit central slope and width π.
example : Real.pi / deriv (fun x : ℝ => 2 * Real.arctan (Real.exp x)) 0 = Real.pi := by
  simpa using (blochWall_minimizer 1 1 zero_lt_one zero_lt_one).2.2.2.2.1

end Coelestis.MaterialsResponse
