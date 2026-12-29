import Coelestis.Elasticity.HertzPlanarCoulombWork

/-!
# EA-22 · Planar work checks

A nonzero bounded compactly supported pressure bump has finite nonnegative work against
vacuum. Equal pressures give exactly zero work of the difference.
-/

set_option autoImplicit false

open MeasureTheory Metric Coelestis.Elasticity

private noncomputable def pressureBump (x : ℂ) : ℝ := max (1 - ‖x‖) 0

private theorem pressureBump_continuous : Continuous pressureBump := by
  unfold pressureBump
  fun_prop

private theorem pressureBump_integrable : Integrable pressureBump := by
  apply pressureBump_continuous.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 1)
  intro x hx
  by_contra! hOutside
  have h : 1 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hOutside
  exact hx (max_eq_right (by linarith : 1 - ‖x‖ ≤ 0))

example : 0 < pressureBump 0 := by norm_num [pressureBump]

example : 0 ≤ ∫ z, planarCoulombPair pressureBump pressureBump z
    ∂((volume : Measure ℂ).prod volume) := by
  have h := planar_coulomb_work_nonneg (f := pressureBump) (g := fun _ => 0)
    pressureBump_continuous.measurable measurable_const pressureBump_integrable (by simp)
    (fun _ => le_max_right _ _) (by simp) (M := 1) (by norm_num)
    (fun x => max_le (by linarith [norm_nonneg x]) (by norm_num)) (by norm_num)
  simpa only [sub_zero] using h

example (p : ℂ → ℝ) : ∫ z, planarCoulombPair (fun x => p x - p x) (fun x => p x - p x) z
      ∂((volume : Measure ℂ).prod volume) = 0 := by
  simp [planarCoulombPair]

open Filter in
example : ¬ ∃ᶠ c : ℝ in atTop, ∀ x : ℂ,
    (∫ y : ℂ, Real.exp (-(c ^ 2) * ‖x - y‖ ^ 2) * pressureBump y) = 0 := by
  intro h
  have hBump := planar_gaussian_zero_of_frequently_zero pressureBump_integrable
    pressureBump_continuous h
  have hAtZero := congrFun hBump 0
  norm_num [pressureBump] at hAtZero

example : 0 < ∫ z, planarCoulombPair pressureBump pressureBump z
    ∂((volume : Measure ℂ).prod volume) := by
  have h := planar_coulomb_work_pos (f := pressureBump) (g := fun _ => 0)
    pressureBump_continuous continuous_const pressureBump_integrable (by simp)
    (fun _ => le_max_right _ _) (by simp) (M := 1) (by norm_num)
    (fun x => max_le (by linarith [norm_nonneg x]) (by norm_num)) (by norm_num)
    (fun hEq => by have h0 := congrFun hEq 0; norm_num [pressureBump] at h0)
  simpa only [sub_zero] using h
