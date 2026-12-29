import Coelestis.Microstructure.AllenCahnMovingDomainComparison

/-! A two-dimensional moving annulus defined by a quadratic level set, with
positive diffusion and reaction and a nonstationary subsolution. -/

set_option autoImplicit false

open Set InnerProductSpace
open scoped Laplacian

namespace CoelestisTest.Microstructure

open Coelestis.Microstructure

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def level (p : ℝ × Plane) : ℝ := ‖p.2‖ ^ 2 - (1 + p.1)

private noncomputable def subProfile (p : ℝ × Plane) : ℝ := level p - 1

private theorem subProfileNonpos (p : ℝ × Plane) (hp : |level p| ≤ 1) :
    subProfile p ≤ 0 :=
  sub_nonpos.mpr ((le_abs_self _).trans hp)

private theorem subProfileTime (t : ℝ) (x : Plane) :
    HasDerivAt (fun s ↦ subProfile (s, x)) (-1) t := by
  change HasDerivAt (fun s ↦ (‖x‖ ^ 2 - (1 + s)) - 1) (-1) t
  simpa only [id_eq] using (((hasDerivAt_id t).const_add 1).const_sub (‖x‖ ^ 2)).sub_const 1

private theorem subProfileSpace (t : ℝ) (x : Plane) :
    ContDiffAt ℝ 2 (fun y ↦ subProfile (t, y)) x :=
  (((contDiff_norm_sq ℝ).sub contDiff_const).sub contDiff_const).contDiffAt

private theorem subProfileLaplacian (t : ℝ) (x : Plane) :
    (Δ (fun y ↦ subProfile (t, y))) x = 4 := by
  have hNorm : ContDiffAt ℝ 2 (fun y : Plane ↦ ‖y‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt
  have hShift : ContDiffAt ℝ 2 (fun _ : Plane ↦ 2 + t) x := contDiffAt_const
  have hEq : (fun y ↦ subProfile (t, y)) =
      (fun y : Plane ↦ ‖y‖ ^ 2) - (fun _ : Plane ↦ 2 + t) := by
    funext y
    change ‖y‖ ^ 2 - (1 + t) - 1 = ‖y‖ ^ 2 - (2 + t)
    ring
  rw [hEq, hNorm.laplacian_sub hShift]
  norm_num [LiebThirring.laplacian_norm_sq, finrank_euclideanSpace_fin]

example : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |level (t, x)| ≤ 1 → subProfile (t, x) ≤ 0 := by
  have hLevel : Continuous level := by unfold level; fun_prop
  have hProfile : Continuous subProfile := by unfold subProfile; fun_prop
  exact allenCahn_moving_tube_cubic_comparison level subProfile (fun _ ↦ 0)
    1 1 2 1 1 hLevel (by
      intro t ht x hx
      have hUpper := (abs_le.mp hx).2
      change ‖x‖ ^ 2 - (1 + t) ≤ 1 at hUpper
      by_contra! hNot
      nlinarith only [ht.2, hUpper, sq_nonneg (‖x‖ - 2), hNot])
    zero_le_one zero_le_one hProfile.continuousOn continuous_const.continuousOn
    (fun t _ x _ ↦ (subProfileTime t x).differentiableAt) (fun _ _ _ _ ↦ differentiableAt_const _)
    (fun t _ x _ ↦ subProfileSpace t x) (fun _ _ _ _ ↦ contDiffAt_const)
    (fun x hx ↦ subProfileNonpos (0, x) hx)
    (fun t _ x hx ↦ subProfileNonpos (t, x) hx.le) (by
      intro t _ x hx
      rw [(subProfileTime t x).deriv, subProfileLaplacian]
      have hNeg := subProfileNonpos (t, x) hx.le
      have hLower : -2 ≤ subProfile (t, x) := by
        have hLevel := (abs_le.mp hx.le).1
        unfold subProfile
        linarith only [hLevel]
      have hCube := mul_nonpos_of_nonpos_of_nonneg hNeg (sq_nonneg (subProfile (t, x)))
      nlinarith only [hLower, hCube]) (by intros; simp)

example : |level (0, (0 : Plane))| = 1 ∧ 1 < |level (1, (0 : Plane))| ∧
    subProfile (0, (0 : Plane)) = -2 := by
  norm_num [level, subProfile]

example : ∃ x : Plane, |level (1 / 2, x)| < 1 ∧ subProfile (1 / 2, x) = -(3 / 2) := by
  let v := EuclideanSpace.basisFun (Fin 2) ℝ
  have hUnit : ‖v 0‖ = 1 := v.norm_eq_one 0
  refine ⟨v 0, ?_⟩
  norm_num [level, subProfile, hUnit]

end CoelestisTest.Microstructure
