import Coelestis.Microstructure.AllenCahnBoundedDomainComparison

set_option autoImplicit false

open Set InnerProductSpace
open scoped Laplacian

namespace CoelestisTest.Microstructure

open Coelestis.Microstructure

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def disk : Set Plane := Metric.ball 0 1

private noncomputable def subProfile (p : ℝ × Plane) : ℝ := ‖p.2‖ ^ 2 - 1

private theorem subProfileNonpos (t : ℝ) {x : Plane} (hx : x ∈ closure disk) :
    subProfile (t, x) ≤ 0 := by
  have hNorm : ‖x‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      (Metric.closure_ball_subset_closedBall hx : x ∈ Metric.closedBall (0 : Plane) 1)
  change ‖x‖ ^ 2 - 1 ≤ 0
  nlinarith only [mul_nonneg (sub_nonneg.mpr hNorm) (add_nonneg (norm_nonneg x) zero_le_one)]

-- The radial quadratic has a nonzero two-dimensional Laplacian.
private theorem subProfileLaplacian (t : ℝ) (x : Plane) :
    (Δ (fun y ↦ subProfile (t, y))) x = 4 := by
  have hDiff : ContDiffAt ℝ 2 (fun y : Plane ↦ ‖y‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt
  have hConst : ContDiffAt ℝ 2 (fun _ : Plane ↦ (1 : ℝ)) x := contDiffAt_const
  have hSub := hDiff.laplacian_sub hConst
  norm_num [LiebThirring.laplacian_norm_sq, finrank_euclideanSpace_fin] at hSub
  exact hSub

-- The unit disk with stationary subsolution ‖x‖²−1 and supersolution zero
-- realizes the cubic comparison hypotheses at positive diffusion and reaction.
example : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closure disk, subProfile (t, x) ≤ 0 := by
  have hContinuous : Continuous subProfile := by unfold subProfile; fun_prop
  have hCompare := allenCahn_bounded_domain_cubic_comparison subProfile (fun _ ↦ 0)
    disk 1 1 1 Metric.isOpen_ball Metric.isBounded_ball zero_le_one zero_le_one
    hContinuous.continuousOn continuous_const.continuousOn
    (fun _ _ x _ ↦ differentiableAt_const (‖x‖ ^ 2 - 1))
    (fun _ _ _ _ ↦ differentiableAt_const (0 : ℝ))
    (fun _ _ _ _ ↦ ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffAt)
    (fun _ _ _ _ ↦ contDiffAt_const)
    (fun x hx ↦ subProfileNonpos 0 hx)
    (fun t _ x hx ↦ subProfileNonpos t (frontier_subset_closure hx)) (by
      intro t _ x hx
      have hDt : deriv (fun s ↦ subProfile (s, x)) t = 0 := deriv_const t (‖x‖ ^ 2 - 1)
      simp only [hDt, subProfileLaplacian, one_mul]
      have hNeg := subProfileNonpos t (subset_closure hx)
      have hCube : subProfile (t, x) ^ 3 ≤ 0 := by
        nlinarith only [mul_nonpos_of_nonpos_of_nonneg hNeg (sq_nonneg (subProfile (t, x)))]
      have hLower : -1 ≤ subProfile (t, x) := by
        unfold subProfile
        linarith only [sq_nonneg ‖x‖]
      linarith only [hCube, hLower]) (by intros; simp)
  exact hCompare

example : (0 : Plane) ∈ disk ∧ subProfile (0, 0) = -1 :=
  ⟨Metric.mem_ball_self zero_lt_one, by simp [subProfile]⟩

end CoelestisTest.Microstructure
