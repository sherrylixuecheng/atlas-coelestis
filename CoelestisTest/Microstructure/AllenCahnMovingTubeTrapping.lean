import Coelestis.Microstructure.AllenCahnMovingTubeTrapping
import ForMathlib.Analysis.RadialLaplacian

/-! A two-dimensional expanding annulus with an actual equilibrium solution.
The initial inner-circle zero attains the signed-distance error bound. -/

set_option autoImplicit false

open Set InnerProductSpace
open scoped Laplacian

namespace CoelestisTest.Microstructure

open Coelestis.Microstructure

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def distance (p : ℝ × Plane) : ℝ := ‖p.2‖ - (2 + p.1)

private theorem distance_time (t : ℝ) (x : Plane) :
    HasDerivAt (fun s ↦ distance (s, x)) (-1) t := by
  change HasDerivAt (fun s ↦ ‖x‖ - (2 + s)) (-1) t
  simpa only [id_eq] using ((hasDerivAt_id t).const_add 2).const_sub ‖x‖

private theorem distance_space (t : ℝ) (x : Plane) (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y ↦ distance (t, y)) x :=
  (contDiffAt_norm ℝ hx).sub contDiffAt_const

private theorem distance_eikonal (t : ℝ) (x : Plane) (hx : x ≠ 0) :
    ‖gradient (fun y ↦ distance (t, y)) x‖ ^ 2 = 1 := by
  have hDiff : DifferentiableAt ℝ (fun y : Plane ↦ ‖y‖) x :=
    (contDiffAt_norm ℝ (n := 2) hx).differentiableAt (by norm_num)
  change ‖gradient (fun y : Plane ↦ ‖y‖ - (2 + t)) x‖ ^ 2 = 1
  rw [gradient, fderiv_sub_const, LinearIsometryEquiv.norm_map, norm_fderiv_norm hDiff, one_pow]

private theorem distance_laplacian (t : ℝ) (x : Plane) (hx : x ≠ 0) :
    (Δ (fun y ↦ distance (t, y))) x = ‖x‖⁻¹ := by
  have hNorm : ContDiffAt ℝ 2 (fun y : Plane ↦ ‖y‖) x := contDiffAt_norm ℝ hx
  have hConst : ContDiffAt ℝ 2 (fun _ : Plane ↦ 2 + t) x := contDiffAt_const
  have hSub := hNorm.laplacian_sub hConst
  change (Δ (fun y ↦ distance (t, y))) x = (Δ (fun y : Plane ↦ ‖y‖)) x -
    (Δ (fun _ : Plane ↦ 2 + t)) x at hSub
  rw [hSub, laplacian_const, Pi.zero_apply, sub_zero]
  have hLap := ForMathlib.laplacian_comp_norm (φ := (id : ℝ → ℝ)) hx contDiffAt_id
  have hDer : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := funext fun z ↦ deriv_id z
  rw [hDer] at hLap
  simpa [finrank_euclideanSpace_fin, show (2 : ℝ) - 1 = 1 by norm_num, one_div] using hLap

private theorem norm_gt_one (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (x : Plane)
    (hx : |distance (t, x)| < 1) : 1 < ‖x‖ := by
  have h := (abs_lt.mp hx).1
  unfold distance at h
  linarith only [ht.1, h]

private theorem datum (t : ℝ) (ht : 0 ≤ t) (x : Plane) (hx : |distance (t, x)| ≤ 1) :
    allenCahnWave 1 (distance (t, x) - (1 + 2 * t)) ≤ 0 ∧
      0 ≤ allenCahnWave 1 (distance (t, x) + (1 + 2 * t)) := by
  have hMono := strictMono_of_deriv_pos (allenCahnWave_deriv_pos (show (0 : ℝ) < 1 by norm_num))
  have hZero : allenCahnWave 1 0 = 0 := by simp [allenCahnWave]
  have h := abs_le.mp hx
  constructor
  · rw [← hZero]
    exact hMono.monotone (by linarith only [ht, h.2])
  · rw [← hZero]
    exact hMono.monotone (by linarith only [ht, h.1])

example : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |distance (t, x)| ≤ 1 →
    |distance (t, x)| ≤ 1 + 2 * t := by
  have hd : Continuous distance := by unfold distance; fun_prop
  have hTrap := allenCahn_moving_tube_zero_trapping distance (fun _ ↦ 0) 1 1 4 1 1 2
    (by norm_num) hd (by
      intro t ht x hx
      have h := (abs_le.mp hx).2
      unfold distance at h
      linarith only [ht.2, h]) continuous_const.continuousOn
    (fun t _ x _ ↦ (distance_time t x).differentiableAt)
    (fun t ht x hx ↦ distance_space t x (norm_pos_iff.mp (zero_lt_one.trans (norm_gt_one t ht x hx))))
    (fun _ _ _ _ ↦ differentiableAt_const _) (fun _ _ _ _ ↦ contDiffAt_const)
    (fun t ht x hx ↦ distance_eikonal t x (norm_pos_iff.mp (zero_lt_one.trans (norm_gt_one t ht x hx))))
    (fun t ht x hx ↦ by
      have hNorm := norm_gt_one t ht x hx
      rw [(distance_time t x).deriv,
        distance_laplacian t x (norm_pos_iff.mp (zero_lt_one.trans hNorm))]
      have hInv : ‖x‖⁻¹ ≤ 1 := by
        rw [← one_div, div_le_one (zero_lt_one.trans hNorm)]
        exact hNorm.le
      have hNonneg : 0 ≤ ‖x‖⁻¹ := inv_nonneg.mpr (norm_nonneg x)
      exact abs_le.mpr ⟨by linarith only [hInv], by linarith only [hNonneg]⟩)
    (by intros; simp [allenCahnProfileResidual])
    (fun x hx ↦ by simpa only [mul_zero, add_zero] using datum 0 le_rfl x hx)
    (fun t ht x hx ↦ datum t ht.1 x hx.le)
  exact fun t ht x hx ↦ (hTrap t ht x hx).2.2 rfl

example : ∃ x : Plane, distance (0, x) = -1 ∧ |distance (0, x)| = 1 := by
  let v := EuclideanSpace.basisFun (Fin 2) ℝ
  have hUnit : ‖v 0‖ = 1 := v.norm_eq_one 0
  refine ⟨v 0, ?_⟩
  norm_num [distance, hUnit]

end CoelestisTest.Microstructure
