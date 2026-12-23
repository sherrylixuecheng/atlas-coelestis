import Coelestis.Plasma.VlasovVelocitySupportBootstrap

/-! Tests for PL-50 (short-time self-consistent velocity support for Vlasov–Poisson;
module docstring says PL-15).

The density and force bounds are applied to a nonzero phase-space slice: the product of
the unit indicator of the spatial ball of radius 1 and the velocity ball of radius 1/2.
Gap: the short-time support theorem is applied to the vacuum (`f = 0`) with one free
characteristic of concrete speed 1/2; no self-consistent nonzero solution is constructed. -/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Metric Set

/-- Unit indicator of the closed ball of radius `r` about the origin. -/
private noncomputable def bump (r : ℝ) : VlasovVelocity3 → ℝ :=
  (closedBall (0 : VlasovVelocity3) r).indicator fun _ => 1

private theorem bump_integrable (r : ℝ) : Integrable (bump r) :=
  (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const measure_closedBall_lt_top.ne)

private theorem bump_nonneg (r : ℝ) (v : VlasovVelocity3) : 0 ≤ bump r v :=
  indicator_nonneg (fun _ _ => zero_le_one) v

private theorem bump_le_one (r : ℝ) (v : VlasovVelocity3) : bump r v ≤ 1 := by
  unfold bump
  by_cases hv : v ∈ closedBall (0 : VlasovVelocity3) r
  · exact (indicator_of_mem hv _).le
  · exact (indicator_of_notMem hv _).le.trans zero_le_one

private theorem bump_far (v : VlasovVelocity3) (hv : 1 ≤ ‖v‖) : bump (1 / 2) v = 0 := by
  have hOut : v ∉ closedBall (0 : VlasovVelocity3) (1 / 2) := by
    rw [mem_closedBall_zero_iff]
    exact not_le.mpr (by linarith)
  unfold bump
  exact indicator_of_notMem hOut _

-- The vacuum force vanishes at every point.
example (x : VlasovVelocity3) : vlasovUnnormalizedForce (fun _ => 0) x = 0 := by
  simp [vlasovUnnormalizedForce]

/-- Known answer: the bump is one at the origin. -/
example : bump (1 / 2) 0 = 1 := by
  unfold bump
  exact indicator_of_mem (mem_closedBall_self (by norm_num)) _

/-- Density bound for the velocity bump: height `M = 1`, support radius `S = 1`. -/
example : (∫ v, bump (1 / 2) v) ≤ (4 * Real.pi / 3) * 1 * 1 ^ 3 :=
  vlasov_density_bounded_by_velocity_ball (bump (1 / 2)) 1 1 one_pos (bump_le_one _)
    (bump_integrable _) bump_far

/-- Force bound for the product slice `bump 1 x * bump (1/2) v`, with mass bound `B` equal to
its total mass; every hypothesis discharged. -/
example (x : VlasovVelocity3) :=
  vlasov_force_bounded_by_velocity_ball (fun y v => bump 1 y * bump (1 / 2) v) 1
    (∫ y, ∫ v, bump 1 y * bump (1 / 2) v) 1 zero_le_one one_pos
    (fun y v => mul_nonneg (bump_nonneg _ _) (bump_nonneg _ _))
    (fun y v => by
      simpa using mul_le_mul (bump_le_one 1 y) (bump_le_one (1 / 2) v)
        (bump_nonneg _ _) zero_le_one)
    (fun y => (bump_integrable (1 / 2)).const_mul _)
    (fun y v hv => by
      show bump 1 y * bump (1 / 2) v = 0
      rw [bump_far v hv, mul_zero])
    (by simp_rw [integral_const_mul]; exact (bump_integrable 1).mul_const _)
    le_rfl x

/-- The short-time support bound for one free characteristic of speed `1/2` in vacuum. -/
example (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(EuclideanSpace.single 0 (1 / 2) : VlasovVelocity3)‖ < 1 := by
  apply vlasov_velocity_support_short_time (Z := Unit)
    (fun _ _ _ => (0 : ℝ)) (fun _ s => s • (EuclideanSpace.single 0 (1 / 2) : VlasovVelocity3))
    (fun _ _ => EuclideanSpace.single 0 (1 / 2))
    (fun _ => ‖(EuclideanSpace.single 0 (1 / 2) : VlasovVelocity3)‖)
    0 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using sub_pos.mpr (show ‖(EuclideanSpace.single 0 (1 / 2) :
      VlasovVelocity3)‖ < 1 by norm_num [EuclideanSpace.single])) continuous_const
    (fun _ _ => ⟨fun _ => le_rfl, ⟨(), rfl⟩⟩)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) ?_ t ht
  intro s _ z
  simpa [vlasovUnnormalizedForce] using
    hasDerivAt_const s (EuclideanSpace.single 0 (1 / 2) : VlasovVelocity3)

-- A free test characteristic can move at any constant speed less than one.
example (u : VlasovVelocity3) (hu : ‖u‖ < 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖u‖ < 1 := by
  apply vlasov_velocity_support_short_time (Z := Unit)
    (fun _ _ _ => (0 : ℝ)) (fun _ s => s • u) (fun _ _ => u) (fun _ => ‖u‖)
    0 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using sub_pos.mpr hu) continuous_const
    (fun _ _ => ⟨fun _ => le_rfl, ⟨(), rfl⟩⟩)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) ?_ t ht
  intro s _ z
  simpa [vlasovUnnormalizedForce] using hasDerivAt_const s u

end Coelestis.Plasma
