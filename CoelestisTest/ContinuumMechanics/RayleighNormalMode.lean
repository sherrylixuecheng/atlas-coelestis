import Coelestis.ContinuumMechanics.RayleighNormalMode

namespace Coelestis.ContinuumMechanics

open Set

-- The bound is meaningful for a nonreal phase speed, even when U equals Re(c).
example : (‖(1 : ℂ)‖ ^ 2 / (((2 : ℝ) - 2) ^ 2 + 3 ^ 2)) = 1 / 9 := by norm_num

-- The zero mode with nonreal phase speed satisfies the mode equation and walls.
example :
    (∫ x in (0 : ℝ)..1, (2 : ℝ) * (‖(0 : ℂ)‖ ^ 2 / ((x ^ 2 - 2) ^ 2 + 3 ^ 2))) = 0 := by
  exact rayleigh_imaginary_identity_of_normal_mode
    (a := 0) (b := 1) (cr := 2) (ci := 3) (k := 1) zero_lt_one (by norm_num)
    (fun x => x ^ 2) (fun _ => 2) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (continuous_id.pow 2).continuousOn continuousOn_const
    (fun x _ => hasDerivAt_const x 0) (fun x _ => hasDerivAt_const x 0)
    rfl rfl (by simp)

-- A strictly convex base flow rules out a nontrivial nonreal mode.
example (φ ψ χ : ℝ → ℂ)
    (hφ : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt φ (ψ x) x)
    (hψ : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (χ x) x)
    (ha : φ 0 = 0) (hb : φ 1 = 0)
    (hEq : ∀ x ∈ Icc (0 : ℝ) 1, χ x =
      ((1 : ℝ) ^ 2 : ℝ) * φ x + (2 : ℂ) * φ x / (⟨x ^ 2 - 2, -(3 : ℝ)⟩ : ℂ)) :
    ∀ x ∈ Ioo (0 : ℝ) 1, φ x = 0 := by
  intro x hx
  by_contra hnz
  obtain ⟨y, _, hzero⟩ := rayleigh_inflection_of_normal_mode
    (a := 0) (b := 1) (cr := 2) (ci := 3) (k := 1) zero_lt_one (by norm_num)
    (fun r => r ^ 2) (fun r => 2 * r) (fun _ => 2) φ ψ χ
    (fun r _ => by simpa using hasDerivAt_pow 2 r)
    (fun r _ => by simpa using (hasDerivAt_id r).const_mul (2 : ℝ))
    continuousOn_const hφ hψ ha hb (by simpa using hEq) ⟨x, hx, hnz⟩
  have hdy : deriv (fun r : ℝ => 2 * r) y = 2 := by
    simp
  rw [hdy] at hzero
  norm_num at hzero

end Coelestis.ContinuumMechanics
