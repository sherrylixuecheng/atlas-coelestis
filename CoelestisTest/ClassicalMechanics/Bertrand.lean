import Coelestis.ClassicalMechanics.Bertrand

/-! CM-11 witnesses: a noncircular Kepler polar orbit and a harmonic ellipse. -/

namespace Coelestis.ClassicalMechanics

example :
    Function.Periodic (fun θ => ((2 + Real.cos θ)⁻¹ * Real.cos θ,
      (2 + Real.cos θ)⁻¹ * Real.sin θ)) (2 * Real.pi) := by
  refine (inverseSquare_polar_periodic (u := fun θ => 2 + Real.cos θ)
    (v := fun θ => -Real.sin θ) (c := 2) (by norm_num) ?_ ?_ ?_).1
  · intro θ
    linarith [Real.neg_one_le_cos θ]
  · exact fun θ => (Real.hasDerivAt_cos θ).const_add 2
  · intro θ
    exact (Real.hasDerivAt_sin θ).neg.congr_deriv (by ring)

example : ((2 + Real.cos Real.pi)⁻¹ * Real.cos Real.pi,
    (2 + Real.cos Real.pi)⁻¹ * Real.sin Real.pi) = ((-1 : ℝ), (0 : ℝ)) := by
  norm_num [Real.cos_pi, Real.sin_pi]

example : Function.Periodic (fun t => (2 * Real.cos t, Real.sin t)) (2 * Real.pi) := by
  have h := (harmonic_cartesian_periodic (x := fun t => 2 * Real.cos t)
    (y := Real.sin) (vx := fun t => 2 * -Real.sin t) (vy := Real.cos)
    (ω := 1) one_pos
    (fun t => (Real.hasDerivAt_cos t).const_mul 2) Real.hasDerivAt_sin
    (fun t => ((Real.hasDerivAt_sin t).neg.const_mul 2).congr_deriv (by norm_num))
    (fun t => (Real.hasDerivAt_cos t).congr_deriv (by norm_num))).1
  simpa only [div_one] using h

example : (2 * Real.cos Real.pi, Real.sin Real.pi) = ((-2 : ℝ), (0 : ℝ)) := by
  norm_num [Real.cos_pi, Real.sin_pi]

example : ∃ k : ℝ, 0 < k ∧ ∀ r : ℝ, 0 < r → r = k * r ^ (1 : ℝ) := by
  apply central_force_power_law_of_constant_slope (F := id) (fun _ hr => hr)
  intro r hr
  simpa [hr.ne'] using hasDerivAt_id r

example : (∀ r : ℝ, 0 < r → (1 : ℝ) * r ^ (-2 : ℝ) = 1 / r ^ (2 : ℕ)) ∨
    (∀ r : ℝ, 0 < r → (1 : ℝ) * r ^ (-2 : ℝ) = 1 * r) :=
  bertrand_power_law_of_cubic_isochrony (p := -2) (k := 1)
    (by norm_num) (by norm_num) (by norm_num)

end Coelestis.ClassicalMechanics
