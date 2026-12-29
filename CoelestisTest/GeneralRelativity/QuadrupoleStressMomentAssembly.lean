import Coelestis.GeneralRelativity.QuadrupoleStressMomentAssembly
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

/-! # GR-09 · A nonzero static compact source -/

set_option autoImplicit false

open MeasureTheory Coelestis.GeneralRelativity
open scoped ContDiff

private def staticBump : ContDiffBump (0 : Fin 3 → ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def staticDensity (_ : ℝ) (x : Fin 3 → ℝ) : ℝ := staticBump x

/-- An energy density equal to one at the origin is compatible with both
continuity equations and zero stress. Its actual quadrupole acceleration
vanishes. -/
example : staticDensity 0 0 = 1 ∧ deriv (deriv (quadrupoleEnergyMoment staticDensity 0 0)) 0 = 0 := by
  let K := tsupport (staticBump : (Fin 3 → ℝ) → ℝ)
  let J : Fin 3 → ℝ → (Fin 3 → ℝ) → ℝ := fun _ _ _ => 0
  let S : Fin 3 → Fin 3 → ℝ → (Fin 3 → ℝ) → ℝ := fun _ _ _ _ => 0
  have hρ : ContDiff ℝ ∞ (Function.uncurry staticDensity) := staticBump.contDiff.comp contDiff_snd
  have hJ (k : Fin 3) : ContDiff ℝ ∞ (Function.uncurry (J k)) := contDiff_const
  have hS (k l : Fin 3) : ContDiff ℝ ∞ (Function.uncurry (S k l)) := contDiff_const
  have hρK (t : ℝ) (x : Fin 3 → ℝ) (hx : x ∉ K) : staticDensity t x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  refine ⟨staticBump.one_of_mem_closedBall (by simp [staticBump]), ?_⟩
  have h := quadrupole_stress_moment_derivatives staticDensity J S hρ hJ hS K
    staticBump.hasCompactSupport hρK (by simp [J]) (by simp [S]) (by simp [S])
    (by simp [staticDensity, J, quadrupoleSpatialDerivative])
    (by simp [J, S, quadrupoleSpatialDerivative]) 0 0 0
  simpa [S] using h.2.deriv

private noncomputable def bumpSlope : (Fin 3 → ℝ) → ℝ :=
  quadrupoleSpatialDerivative 0 staticBump

private noncomputable def bumpCurvature : (Fin 3 → ℝ) → ℝ :=
  quadrupoleSpatialDerivative 0 bumpSlope

private noncomputable def dynamicDensity (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (t ^ 2 / 2) * bumpCurvature x

private noncomputable def dynamicMomentum (i : Fin 3) (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  if i = 0 then (-t) * bumpSlope x else 0

private noncomputable def dynamicStress (i j : Fin 3) (_ : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  if i = 0 ∧ j = 0 then staticBump x else 0

/-- The three manufactured source profiles obey both continuity equations.
The diagonal energy quadrupole has strictly positive acceleration. -/
example : 0 < deriv (deriv (quadrupoleEnergyMoment dynamicDensity 0 0)) 0 := by
  let K := tsupport (staticBump : (Fin 3 → ℝ) → ℝ)
  have hb : ContDiff ℝ ∞ (staticBump : (Fin 3 → ℝ) → ℝ) := staticBump.contDiff
  have hSpatial {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (quadrupoleSpatialDerivative 0 f) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hSlope : ContDiff ℝ ∞ bumpSlope := hSpatial hb
  have hCurvature : ContDiff ℝ ∞ bumpCurvature := hSpatial hSlope
  have hSlopeSupp : tsupport bumpSlope ⊆ K := tsupport_fderiv_apply_subset ℝ _
  have hCurvatureSupp : tsupport bumpCurvature ⊆ K :=
    (tsupport_fderiv_apply_subset ℝ (Pi.single 0 1 : Fin 3 → ℝ)).trans hSlopeSupp
  have hSlopeZero (x : Fin 3 → ℝ) (hx : x ∉ K) : bumpSlope x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => hx (hSlopeSupp hm))
  have hCurvatureZero (x : Fin 3 → ℝ) (hx : x ∉ K) : bumpCurvature x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => hx (hCurvatureSupp hm))
  have hρ : ContDiff ℝ ∞ (Function.uncurry dynamicDensity) :=
    ((contDiff_fst.pow 2).div_const 2).mul (hCurvature.comp contDiff_snd)
  have hJ (i : Fin 3) : ContDiff ℝ ∞ (Function.uncurry (dynamicMomentum i)) := by
    have hFun : Function.uncurry (dynamicMomentum i) =
        if i = 0 then (fun p => -p.1 * bumpSlope p.2) else (fun _ => 0) := by
      by_cases hi : i = 0 <;> simp only [hi, ite_true, ite_false] <;> funext p <;>
        simp [Function.uncurry, dynamicMomentum, hi]
    rw [hFun]
    split_ifs
    · exact contDiff_fst.neg.mul (hSlope.comp contDiff_snd)
    · exact contDiff_const
  have hS (i j : Fin 3) : ContDiff ℝ ∞ (Function.uncurry (dynamicStress i j)) := by
    have hFun : Function.uncurry (dynamicStress i j) =
        if i = 0 ∧ j = 0 then (fun p => staticBump p.2) else (fun _ => 0) := by
      by_cases hij : i = 0 ∧ j = 0 <;> simp only [hij, ite_true, ite_false] <;> funext p <;>
        simp [Function.uncurry, dynamicStress, hij]
    rw [hFun]
    split_ifs
    · exact hb.comp contDiff_snd
    · exact contDiff_const
  have hTimeDensity (t : ℝ) (x : Fin 3 → ℝ) :
      deriv (fun s => dynamicDensity s x) t = t * bumpCurvature x := by
    have h := ((((hasDerivAt_id t).pow 2).div_const 2).mul_const (bumpCurvature x)).deriv
    simp only [Pi.pow_apply, id_eq] at h
    unfold dynamicDensity
    rw [h]
    ring
  have hSpaceMomentum (k : Fin 3) (t : ℝ) (x : Fin 3 → ℝ) :
      quadrupoleSpatialDerivative k (dynamicMomentum k t) x =
        if k = 0 then (-t) * bumpCurvature x else 0 := by
    by_cases hk : k = 0
    · subst k
      have h : DifferentiableAt ℝ bumpSlope x := hSlope.differentiable (by simp) x
      rw [show dynamicMomentum 0 t = (fun y => (-t) * bumpSlope y) from
        funext fun y => by simp [dynamicMomentum]]
      simp only [ite_true, quadrupoleSpatialDerivative, fderiv_const_mul h,
        _root_.smul_apply, smul_eq_mul, bumpCurvature]
    · rw [show dynamicMomentum k t = (fun _ => 0) from funext fun y => by simp [dynamicMomentum, hk]]
      simp [hk, quadrupoleSpatialDerivative]
  have hTimeMomentum (i : Fin 3) (t : ℝ) (x : Fin 3 → ℝ) :
      deriv (fun s => dynamicMomentum i s x) t = if i = 0 then -bumpSlope x else 0 := by
    by_cases hi : i = 0
    · simp only [dynamicMomentum, hi, ite_true]
      simpa only [Pi.neg_apply, id_eq, neg_mul, one_mul] using (((hasDerivAt_id t).neg).mul_const (bumpSlope x)).deriv
    · simp [dynamicMomentum, hi]
  have hSpaceStress (k i : Fin 3) (t : ℝ) (x : Fin 3 → ℝ) :
      quadrupoleSpatialDerivative k (dynamicStress k i t) x =
        if k = 0 ∧ i = 0 then bumpSlope x else 0 := by
    by_cases hki : k = 0 ∧ i = 0
    · obtain ⟨rfl, rfl⟩ := hki
      rw [show dynamicStress 0 0 t = (staticBump : (Fin 3 → ℝ) → ℝ) from
        funext fun y => by simp [dynamicStress]]
      simp [bumpSlope]
    · rw [show dynamicStress k i t = (fun _ => 0) from funext fun y => by simp [dynamicStress, hki]]
      simp [hki, quadrupoleSpatialDerivative]
  have hEnergy (t : ℝ) (x : Fin 3 → ℝ) :
      deriv (fun s => dynamicDensity s x) t +
        ∑ k, quadrupoleSpatialDerivative k (dynamicMomentum k t) x = 0 := by
    simp [hTimeDensity, hSpaceMomentum, Finset.sum_ite_eq']
  have hMomentum (i : Fin 3) (t : ℝ) (x : Fin 3 → ℝ) :
      deriv (fun s => dynamicMomentum i s x) t +
        ∑ k, quadrupoleSpatialDerivative k (dynamicStress k i t) x = 0 := by
    by_cases hi : i = 0 <;> simp [hTimeMomentum, hSpaceStress, hi, Finset.sum_ite_eq']
  have h := quadrupole_stress_moment_derivatives dynamicDensity dynamicMomentum dynamicStress
    hρ hJ hS K staticBump.hasCompactSupport
    (fun t x hx => by simp [dynamicDensity, hCurvatureZero x hx])
    (fun i t x hx => by simp [dynamicMomentum, hSlopeZero x hx])
    (fun i j t x hx => by simp [dynamicStress, image_eq_zero_of_notMem_tsupport hx])
    (fun i j t x => by simp [dynamicStress, and_comm]) hEnergy hMomentum 0 0 0
  have hb₀ : staticBump (0 : Fin 3 → ℝ) = 1 :=
    staticBump.one_of_mem_closedBall (by simp [staticBump])
  have hPos : 0 < ∫ x, staticBump x :=
    integral_pos_of_integrable_nonneg_ne_zero staticBump.continuous
      (staticBump.continuous.integrable_of_hasCompactSupport staticBump.hasCompactSupport)
      (fun x => staticBump.nonneg (x := x)) (by rw [hb₀]; exact one_ne_zero)
  rw [h.2.deriv]
  simpa [dynamicStress] using mul_pos (show (0 : ℝ) < 2 from by norm_num) hPos
