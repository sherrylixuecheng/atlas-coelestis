import Coelestis.MaterialsResponse.BlochWallH1Coercivity

/-!
# MR-22 · Nonzero native H¹ variation of the centered unit wall

A smooth compact odd scalar profile is lifted to Euclidean dimension
one and inserted into the native H¹ graph. Its pulled-back base
coordinate has positive mass and is orthogonal to the actual wall
speed. The whole-space estimate uses its actual weak derivative.
On the inner interval of length one the weak derivative equals one
almost everywhere, giving a squared derivative integral of one.
-/

set_option autoImplicit false
open Function Filter MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Topology

namespace Coelestis.MaterialsResponse

private noncomputable def sampleAxis :=
  (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm

private noncomputable def sampleBump : ContDiffBump (0 : ℝ) :=
  { rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

private noncomputable def sampleScalar (x : ℝ) : ℝ := x * sampleBump x

private lemma sampleScalar_smooth : ContDiff ℝ (⊤ : ℕ∞) sampleScalar :=
  contDiff_id.mul sampleBump.contDiff

private lemma sampleScalar_support : HasCompactSupport sampleScalar :=
  sampleBump.hasCompactSupport.mul_left (f := id)

private noncomputable def sampleNative (x : ℝ^1) : ℝ := sampleScalar (sampleAxis.symm x)

private lemma sampleNative_smooth : ContDiff ℝ (⊤ : ℕ∞) sampleNative :=
  sampleScalar_smooth.comp sampleAxis.symm.contDiff

private lemma sampleNative_support : HasCompactSupport sampleNative :=
  sampleScalar_support.comp_homeomorph sampleAxis.symm.toHomeomorph

private noncomputable def sampleH1 : H1Space 1 :=
  mkWkpSpaceOnOfContDiff (f := sampleNative) sampleNative_smooth sampleNative_support

private noncomputable def unitWall (x : ℝ) : ℝ := 2 * Real.arctan (Real.exp x)

private lemma unitWall_deriv : deriv unitWall = fun x => Real.sin (unitWall x) := by
  funext x
  have h := (blochWall_minimizer 1 1 one_pos one_pos).2.2.1 x
  change deriv (fun y : ℝ => 2 * Real.arctan (Real.exp y)) x =
    Real.sin (2 * Real.arctan (Real.exp x))
  simpa only [div_self one_ne_zero, one_mul] using h.deriv

private lemma unitWall_speed_even (x : ℝ) : deriv unitWall (-x) = deriv unitWall x := by
  rw [unitWall_deriv]
  change Real.sin (2 * Real.arctan (Real.exp (-x))) = Real.sin (2 * Real.arctan (Real.exp x))
  rw [Real.exp_neg, Real.arctan_inv_of_pos (Real.exp_pos x),
    show 2 * (Real.pi / 2 - Real.arctan (Real.exp x)) =
      Real.pi - 2 * Real.arctan (Real.exp x) by ring, Real.sin_pi_sub]

private lemma sampleScalar_orth : (∫ x, sampleScalar x * deriv unitWall x) = 0 := by
  let f (x : ℝ) := sampleScalar x * deriv unitWall x
  have hodd (x : ℝ) : f (-x) = -f x := by
    dsimp only [f, sampleScalar]
    rw [sampleBump.neg, unitWall_speed_even]
    ring
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding f
  have hh : (∫ x, f (-x)) = ∫ x, -f x :=
    integral_congr_ae (ae_of_all _ hodd)
  change (∫ x, f (-x)) = ∫ x, f x at h
  rw [hh, integral_neg] at h
  linarith

private lemma sampleAxis_measurePreserving :
    MeasurePreserving sampleAxis volume (domainMeasure 1 Set.univ) := by
  have heq : sampleAxis = WithLp.toLp 2 ∘ ⇑(MeasurableEquiv.funUnique (Fin 1) ℝ).symm := by
    ext t
    simp [sampleAxis, PiLp.equivOfUnique_symm_apply]
  rw [heq]
  simpa only [domainMeasure, Measure.restrict_univ] using
    (PiLp.volume_preserving_toLp (Fin 1)).comp
      ((volume_preserving_funUnique (Fin 1) ℝ).symm _)

private lemma sampleH1_base :
    (fun x : ℝ => (wkpBaseCoordinateCLM sampleH1) (sampleAxis x))
      =ᵐ[volume] sampleScalar := by
  have hbase : ((wkpBaseCoordinateCLM sampleH1 : DerivLp 1 2 Set.univ) : ℝ^1 → ℝ)
      =ᵐ[domainMeasure 1 Set.univ] sampleNative := by
    simpa only [sampleH1, wkpBaseCoordinateCLM_apply, baseIndex_toList, PDE.iteratedPartialDeriv] using
      (mkWkpSpaceOnOfContDiff_apply_ae (n := 1) (k := 1) (p := (2 : ℝ≥0∞))
        (Ω := Set.univ) (f := sampleNative) sampleNative_smooth sampleNative_support
        (baseIndex 1 1))
  have h := sampleAxis_measurePreserving.quasiMeasurePreserving.ae_eq_comp hbase
  simpa only [Function.comp_def, sampleNative, ContinuousLinearEquiv.symm_apply_apply] using h

private lemma sampleH1_derivative :
    (fun x : ℝ => (wkpCoordinateCLM (singleDerivIndex (n := 1) 0) sampleH1) (sampleAxis x))
      =ᵐ[volume] deriv sampleScalar := by
  have hnative : ((wkpCoordinateCLM (singleDerivIndex (n := 1) 0) sampleH1 :
      DerivLp 1 2 Set.univ) : ℝ^1 → ℝ) =ᵐ[domainMeasure 1 Set.univ]
        fun y => (∂[0] sampleNative) y := by
    simpa only [sampleH1, wkpCoordinateCLM_apply, singleDerivIndex_toList, PDE.iteratedPartialDeriv]
      using (mkWkpSpaceOnOfContDiff_apply_ae (n := 1) (k := 1) (p := (2 : ℝ≥0∞))
        (Ω := Set.univ) (f := sampleNative) sampleNative_smooth sampleNative_support
        (singleDerivIndex (n := 1) 0))
  have hpull : sampleNative ∘ sampleAxis = sampleScalar := by
    funext x
    simp only [Function.comp_apply, sampleNative, ContinuousLinearEquiv.symm_apply_apply]
  refine (sampleAxis_measurePreserving.quasiMeasurePreserving.ae_eq_comp hnative).trans ?_
  refine ae_of_all _ fun x => ?_
  rw [← hpull]
  exact (PDE.deriv_comp_equivOfUnique_symm sampleNative x
    (sampleNative_smooth.differentiable (by simp)).differentiableAt).symm

private lemma sampleH1_orth :
    (∫ x, (wkpBaseCoordinateCLM sampleH1) (sampleAxis x) * deriv unitWall x) = 0 := by
  have hIntegral :
      (∫ x, (wkpBaseCoordinateCLM sampleH1) (sampleAxis x) * deriv unitWall x) =
        ∫ x, sampleScalar x * deriv unitWall x :=
    integral_congr_ae (sampleH1_base.mono fun x hx =>
      congrArg (fun t : ℝ => t * deriv unitWall x) hx)
  exact hIntegral.trans sampleScalar_orth

private lemma sampleH1_mass_pos :
    0 < ∫ x, ((wkpBaseCoordinateCLM sampleH1) (sampleAxis x)) ^ 2 := by
  have hMass : (∫ x, ((wkpBaseCoordinateCLM sampleH1) (sampleAxis x)) ^ 2) =
      ∫ x, sampleScalar x ^ 2 :=
    integral_congr_ae (sampleH1_base.mono fun _ hx => congrArg (fun t : ℝ => t ^ 2) hx)
  rw [hMass]
  have hOne : sampleScalar 1 = 1 := by
    have hB : sampleBump 1 = 1 := by
      apply sampleBump.one_of_mem_closedBall
      norm_num [sampleBump, Metric.mem_closedBall, Real.dist_eq]
    simp [sampleScalar, hB]
  have hs : HasCompactSupport (fun x => sampleScalar x ^ 2) := by
    simp only [pow_two]
    change HasCompactSupport (sampleScalar * sampleScalar)
    exact sampleScalar_support.mul_right
  exact (sampleScalar_smooth.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hs (fun _ => sq_nonneg _) (show sampleScalar 1 ^ 2 ≠ 0 by rw [hOne]; norm_num)

private lemma unitWall_H1_bound (U : H1Space 1)
    (hOrth : (∫ x, (wkpBaseCoordinateCLM U) (sampleAxis x) * deriv unitWall x) = 0) :
    (∫ x, ((wkpBaseCoordinateCLM U) (sampleAxis x)) ^ 2) ≤
      ∫ x, ((wkpCoordinateCLM (singleDerivIndex (n := 1) 0) U) (sampleAxis x) -
        Real.cos (unitWall x) * (wkpBaseCoordinateCLM U) (sampleAxis x)) ^ 2 := by
  let θ (x : ℝ) := 2 * Real.arctan (Real.exp ((1 : ℝ) / 1 * (x - 0)))
  have hUnit : θ = unitWall := by
    funext x
    simp [θ, unitWall]
  have hPair : (∫ x, (wkpBaseCoordinateCLM U) (sampleAxis x) * deriv θ x) = 0 := by
    rw [hUnit]
    exact hOrth
  have hBound :
      (1 : ℝ) ^ 2 * (∫ x, ((wkpBaseCoordinateCLM U) (sampleAxis x)) ^ 2) ≤
        ∫ x, (1 * (wkpCoordinateCLM (singleDerivIndex (n := 1) 0) U) (sampleAxis x) -
          1 * Real.cos (θ x) * (wkpBaseCoordinateCLM U) (sampleAxis x)) ^ 2 :=
    blochWall_coercive_orthogonal_H1 U 1 1 0 one_pos one_pos hPair
  simpa only [hUnit, one_pow, one_mul] using hBound

example :
    let η := fun x : ℝ => (wkpBaseCoordinateCLM sampleH1) (sampleAxis x)
    let d := fun x : ℝ => (wkpCoordinateCLM (singleDerivIndex (n := 1) 0) sampleH1) (sampleAxis x)
    0 < (∫ x, η x ^ 2) ∧ (∫ x, η x * deriv unitWall x) = 0 ∧
      (∫ x, η x ^ 2) ≤ ∫ x, (d x - Real.cos (unitWall x) * η x) ^ 2 := by
  exact ⟨sampleH1_mass_pos, sampleH1_orth, unitWall_H1_bound sampleH1 sampleH1_orth⟩

example :
    let d := fun x : ℝ => (wkpCoordinateCLM (singleDerivIndex (n := 1) 0) sampleH1) (sampleAxis x)
    (∫ x in Ioo (-(1 / 2) : ℝ) (1 / 2), d x ^ 2) = 1 := by
  intro d
  let J := Ioo (-(1 / 2) : ℝ) (1 / 2)
  have hd : d =ᵐ[volume.restrict J] deriv sampleScalar :=
    ae_restrict_of_ae sampleH1_derivative
  have hone : deriv sampleScalar =ᵐ[volume.restrict J] fun _ => 1 := by
    change ∀ᵐ x ∂(volume.restrict J), deriv sampleScalar x = 1
    refine (ae_restrict_iff' (show MeasurableSet J from measurableSet_Ioo)).2 ?_
    refine ae_of_all _ fun x hx => ?_
    have hx' : -(1 / 2) < x ∧ x < 1 / 2 := hx
    have heq : sampleScalar =ᶠ[𝓝 x] id := by
      filter_upwards [Ioo_mem_nhds (by linarith [hx'.1] : -1 < x)
        (by linarith [hx'.2] : x < 1)] with y hy
      have hB : sampleBump y = 1 := by
        apply sampleBump.one_of_mem_closedBall
        change dist y 0 ≤ (1 : ℝ)
        rw [Real.dist_eq, sub_zero, abs_le]
        exact ⟨hy.1.le, hy.2.le⟩
      simp only [sampleScalar, hB, mul_one, id_eq]
    exact heq.deriv_eq.trans (deriv_id x)
  change (∫ x in J, d x ^ 2) = 1
  calc
    _ = ∫ _ in J, (1 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [hd.trans hone] with x hx
      simp only [hx, one_pow]
    _ = 1 := by
      norm_num [J, setIntegral_const, Real.volume_real_Ioo]

end Coelestis.MaterialsResponse
