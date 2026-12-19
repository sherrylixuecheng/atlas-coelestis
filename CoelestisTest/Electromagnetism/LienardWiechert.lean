import Coelestis.Electromagnetism.LienardWiechert

/-! EL-14 non-vacuity and a radial moving-charge check of the Jacobian correction. -/

namespace CoelestisTest.Electromagnetism

open Coelestis.Electromagnetism
open scoped InnerProductSpace NNReal

set_option autoImplicit false

private noncomputable def direction : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 1

private noncomputable def trajectory (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  u • direction

private theorem norm_direction : ‖direction‖ = 1 := by
  simp [direction]

private theorem trajectory_lipschitz : LipschitzWith 1 trajectory := by
  apply LipschitzWith.of_dist_le_mul
  intro u w
  simp [trajectory, dist_eq_norm, ← sub_smul, norm_smul, norm_direction]

private theorem trajectory_derivative : HasDerivAt trajectory direction 1 := by
  unfold trajectory
  have h := ((ContinuousLinearMap.toSpanSingleton ℝ direction).hasFDerivAt (x := (1 : ℝ))).hasDerivAt
  rwa [ContinuousLinearMap.toSpanSingleton_apply_one] at h

private theorem observer_off_worldline : (3 : ℝ) • direction ≠ trajectory 2 := by
  intro h
  have hnorm := congrArg norm h
  norm_num [trajectory, norm_smul, norm_direction] at hnorm

private theorem retarded_event : lwArrivalTime trajectory ((3 : ℝ) • direction) 2 1 = 2 := by
  unfold lwArrivalTime trajectory
  rw [← sub_smul, norm_smul, norm_direction]
  norm_num

-- For t = 2 and x = 3 e, the unique emission time is 1 and R = 2.
example : ∃ s, lwArrivalTime trajectory ((3 : ℝ) • direction) 2 s = 2 ∧ s < 2 ∧
    ∀ u, lwArrivalTime trajectory ((3 : ℝ) • direction) 2 u = 2 → u = s :=
  lw_retarded_time_exists_unique _ _ 2 (by norm_num) (by norm_num)
    trajectory_lipschitz observer_off_worldline

-- With v = e, c = 2, ε₀ = 1 and q = 4π, the Jacobian halves R in the denominator.
example :
    lwRetardedScalar trajectory ((3 : ℝ) • direction) 2 1 (4 * Real.pi) 1 = 1 ∧
    lwRetardedVector trajectory ((3 : ℝ) • direction) 2 1 (4 * Real.pi) 1 =
      (1 / 4 : ℝ) • direction := by
  obtain ⟨hscalar, hvector⟩ := lienard_wiechert_potentials trajectory ((3 : ℝ) • direction)
    (ε₀ := 1) (4 * Real.pi) (by norm_num) (by norm_num) (by norm_num)
    trajectory_lipschitz trajectory_derivative.differentiableAt observer_off_worldline retarded_event
  have hdisp : (3 : ℝ) • direction - trajectory 1 = (2 : ℝ) • direction := by
    simp only [trajectory, ← sub_smul]
    norm_num
  have hinner : ⟪direction, direction⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_direction, one_pow]
  rw [hdisp, trajectory_derivative.deriv, real_inner_smul_left, hinner,
    norm_smul, norm_direction] at hscalar
  norm_num [Real.pi_ne_zero] at hscalar
  exact ⟨hscalar, by rw [hvector, hscalar, trajectory_derivative.deriv]; norm_num⟩

end CoelestisTest.Electromagnetism
