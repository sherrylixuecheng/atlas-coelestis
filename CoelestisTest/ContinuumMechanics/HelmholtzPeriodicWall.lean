import Coelestis.ContinuumMechanics.HelmholtzPeriodicWall

/-! Rigid rotation has curl (0,0,2). The cylindrical wall is tangent to
that curl, and both independently parametrized horizontal disks carry
flux 2π. -/

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics

open Coelestis.ContinuumMechanics Coelestis.Plasma Real Set
open scoped Matrix

local notation "R3" => (Fin 3 → ℝ)

private noncomputable def rotation : R3 →L[ℝ] R3 :=
  ContinuousLinearMap.pi
    ![-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1,
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0, 0]

private theorem rotation_apply (x : R3) : rotation x = ![-x 1, x 0, 0] := by
  funext i
  fin_cases i <;> simp [rotation, ContinuousLinearMap.pi_apply]

private theorem rotation_curl (x : R3) :
    cartesianCurl (patchDeformationMatrix (fderiv ℝ rotation x)) = (![0, 0, 2] : R3) := by
  rw [rotation.fderiv]
  funext i
  fin_cases i <;> norm_num [cartesianCurl, patchDeformationMatrix, rotation_apply]

private noncomputable def cylinder (p : ℝ × ℝ) : R3 :=
  ![Real.cos p.2, Real.sin p.2, p.1]

private def flatDisk (z : ℝ) (p : ℝ × ℝ) : R3 := ![p.1, p.2, z]

private theorem cylinder_smooth : ContDiff ℝ 2 cylinder := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · simpa [cylinder, Function.comp_def] using (Real.contDiff_cos.comp contDiff_snd :
      ContDiff ℝ 2 (fun p : ℝ × ℝ => Real.cos p.2))
  · simpa [cylinder, Function.comp_def] using (Real.contDiff_sin.comp contDiff_snd :
      ContDiff ℝ 2 (fun p : ℝ × ℝ => Real.sin p.2))
  · simpa [cylinder] using (contDiff_fst : ContDiff ℝ 2 (Prod.fst : ℝ × ℝ → ℝ))

private theorem flatDisk_smooth (z : ℝ) : ContDiff ℝ 2 (flatDisk z) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · simpa [flatDisk] using (contDiff_fst : ContDiff ℝ 2 (Prod.fst : ℝ × ℝ → ℝ))
  · simpa [flatDisk] using (contDiff_snd : ContDiff ℝ 2 (Prod.snd : ℝ × ℝ → ℝ))
  · simpa [flatDisk] using (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ × ℝ => z))

private theorem cylinder_axial (s θ : ℝ) :
    fderiv ℝ cylinder (s, θ) (1, 0) = (![0, 0, 1] : R3) := by
  have h := ((cylinder_smooth.differentiable (by norm_num)) (s, θ)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s θ))
  have hExplicit : HasDerivAt (fun x : ℝ => cylinder (x, θ)) (![0, 0, 1] : R3) s := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [cylinder] using hasDerivAt_const s (Real.cos θ)
    · simpa [cylinder] using hasDerivAt_const s (Real.sin θ)
    · simpa [cylinder] using hasDerivAt_id' s
  exact h.unique hExplicit

private theorem cylinder_angular_deriv (s θ : ℝ) :
    HasDerivAt (fun y : ℝ => cylinder (s, y)) (![-Real.sin θ, Real.cos θ, 0] : R3) θ := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [cylinder] using Real.hasDerivAt_cos θ
  · simpa [cylinder] using Real.hasDerivAt_sin θ
  · simpa [cylinder] using hasDerivAt_const θ s

private theorem cylinder_seam (s : ℝ) : cylinder (s, 0) = cylinder (s, 2 * π) := by
  simp [cylinder, Real.cos_two_pi, Real.sin_two_pi]

private theorem cylinder_zero_wall (s θ : ℝ) :
    vortexWallFluxDensity rotation cylinder (s, θ) = 0 := by
  rw [vortexWallFluxDensity, rotation_curl, cylinder_axial]
  simp [materialFluxFrame, Matrix.det_fin_three]

private theorem flatDisk_boundary (z θ : ℝ) : polarPatch (flatDisk z) (1, θ) = cylinder (z, θ) := by
  simp [polarPatch, flatDisk, cylinder]

private theorem lower_disk_flux : vortexDiskFlux rotation (flatDisk 0) = 2 * π := by
  let P := polarPatch (flatDisk 0)
  have hP : ContDiff ℝ 2 P := (flatDisk_smooth 0).comp
    ((contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
      (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd)))
  have hS := stokes_disk rotation rotation.contDiff P hP
    (fun r => by simp [P, polarPatch, Real.cos_two_pi, Real.sin_two_pi])
    (fun θ => by simp [P, polarPatch])
  change vortexDiskFlux rotation (flatDisk 0) = _
    at hS
  have hDensity (θ : ℝ) : rotation (P (1, θ)) ⬝ᵥ fderiv ℝ P (1, θ) (0, 1) = 1 := by
    have h := ((hP.differentiable (by norm_num)) (1, θ)).hasFDerivAt.comp_hasDerivAt θ
      ((hasDerivAt_const θ (1 : ℝ)).prodMk (hasDerivAt_id' θ))
    have hEq : (fun y => P (1, y)) = fun y => cylinder (0, y) :=
      funext (flatDisk_boundary 0)
    have hDer : fderiv ℝ P (1, θ) (0, 1) = (![-Real.sin θ, Real.cos θ, 0] : R3) :=
      (h.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun hEq.symm))).unique
        (cylinder_angular_deriv 0 θ)
    rw [show P (1, θ) = cylinder (0, θ) from flatDisk_boundary 0 θ, rotation_apply, hDer]
    simp only [cylinder, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [hS]
  simp [hDensity, intervalIntegral.integral_const]

example : vortexWallCirculation rotation cylinder 0 = vortexWallCirculation rotation cylinder 1 :=
  periodic_vortex_wall_circulation_eq rotation rotation.contDiff cylinder cylinder_smooth
    0 1 (by norm_num) (fun s _ => cylinder_seam s) (fun s _ θ _ => cylinder_zero_wall s θ)

example : vortexDiskFlux rotation (flatDisk 0) = 2 * π ∧
    vortexDiskFlux rotation (flatDisk 1) = 2 * π := by
  have h := helmholtz_periodic_wall_disk_flux_eq rotation rotation.contDiff cylinder
    (flatDisk 0) (flatDisk 1) cylinder_smooth (flatDisk_smooth 0) (flatDisk_smooth 1)
    0 1 (by norm_num) (fun s _ => cylinder_seam s) (fun s _ θ _ => cylinder_zero_wall s θ)
    (fun θ _ => flatDisk_boundary 0 θ) (fun θ _ => flatDisk_boundary 1 θ)
  exact ⟨lower_disk_flux, h.symm.trans lower_disk_flux⟩

end CoelestisTest.ContinuumMechanics
