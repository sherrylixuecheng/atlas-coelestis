import Coelestis.MaterialsResponse.BlochWallThresholdNonattainment

/-!
# MR-22 · Nonzero native variation strictly above the unit threshold

The centered unit wall has even translation speed. A compact odd
bump profile is lifted to the actual native whole-line H¹ graph.
Its base coordinate has positive squared mass, hence the sample
is nonzero. Its exact zero translation pairing gives strict
quadratic inequality at the unit coefficient.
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
  have hpull : sampleNative ∘ sampleAxis = sampleScalar := by
    funext x
    simp only [Function.comp_apply, sampleNative, ContinuousLinearEquiv.symm_apply_apply]
  have h := sampleAxis_measurePreserving.quasiMeasurePreserving.ae_eq_comp hbase
  rw [hpull] at h
  exact h

private lemma sampleH1_mass_pos : 0 < blochWallH1Mass sampleH1 := by
  have hOne : sampleScalar 1 = 1 := by
    have hB : sampleBump 1 = 1 := by
      apply sampleBump.one_of_mem_closedBall
      norm_num [sampleBump, Metric.mem_closedBall, Real.dist_eq]
    simp [sampleScalar, hB]
  have hs : HasCompactSupport (fun x => sampleScalar x ^ 2) := by
    simp only [pow_two]
    change HasCompactSupport (sampleScalar * sampleScalar)
    exact sampleScalar_support.mul_right
  have hMass : blochWallH1Mass sampleH1 = ∫ x, sampleScalar x ^ 2 :=
    integral_congr_ae (sampleH1_base.mono fun _ hx => congrArg (· ^ 2) hx)
  rw [hMass]
  exact (sampleScalar_smooth.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hs (fun _ => sq_nonneg _) (show sampleScalar 1 ^ 2 ≠ 0 by rw [hOne]; norm_num)

private lemma sampleH1_ne_zero : sampleH1 ≠ 0 := by
  intro hzero
  have hZeroCoordinate : ((0 : DerivLp 1 2 Set.univ) : ℝ^1 → ℝ)
      =ᵐ[domainMeasure 1 Set.univ] (fun _ => 0) :=
    Lp.coeFn_zero ℝ 2 (domainMeasure 1 Set.univ)
  have hPull := sampleAxis_measurePreserving.quasiMeasurePreserving.ae_eq_comp hZeroCoordinate
  have hMassZero : blochWallH1Mass (0 : H1Space 1) = 0 := by
    unfold blochWallH1Mass
    rw [map_zero]
    calc
      _ = ∫ _ : ℝ, (0 : ℝ) := integral_congr_ae (hPull.mono fun x hx => by
        change ((0 : DerivLp 1 2 Set.univ) (sampleAxis x)) ^ 2 = 0
        have hx' : (0 : DerivLp 1 2 Set.univ) (sampleAxis x) = 0 := hx
        simp only [hx', zero_pow (by decide : (2 : ℕ) ≠ 0)])
      _ = 0 := integral_zero ℝ ℝ (μ := volume)
  exact sampleH1_mass_pos.ne' (hzero.symm ▸ hMassZero)

private lemma sampleH1_orth : blochWallH1Pairing sampleH1 1 1 0 = 0 := by
  have hUnit : (fun x : ℝ => 2 * Real.arctan (Real.exp ((1 : ℝ) / 1 * (x - 0)))) = unitWall := by
    funext x
    simp [unitWall]
  unfold blochWallH1Pairing
  dsimp only
  rw [hUnit]
  calc
    _ = ∫ x, sampleScalar x * deriv unitWall x :=
      integral_congr_ae (sampleH1_base.mono fun x hx =>
        congrArg (fun t : ℝ => t * deriv unitWall x) hx)
    _ = 0 := sampleScalar_orth

example : 0 < blochWallH1Mass sampleH1 ∧
    blochWallH1Pairing sampleH1 1 1 0 = 0 ∧
    blochWallH1Mass sampleH1 < blochWallH1Square sampleH1 1 1 0 := by
  refine ⟨sampleH1_mass_pos, sampleH1_orth, ?_⟩
  simpa only [one_pow, one_mul] using
    blochWall_H1_threshold_nonattainment sampleH1 1 1 0 one_pos one_pos
      sampleH1_ne_zero sampleH1_orth

end Coelestis.MaterialsResponse
