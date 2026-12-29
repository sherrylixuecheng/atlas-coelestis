import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# EA-14 · Identifying a constant halfspace flux with a compact product test

In a measure-preserving Cartesian normal frame, use a compact tangential
bump and a compact normal bump equal to one at zero. The tangential
derivative terms integrate to zero by reflection. The exact integrals of
the normal bump derivative on the two half-lines are one and minus one.
Thus weak flux balance forces equality of the normal components.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped ContDiff

namespace Coelestis.Elasticity

private abbrev X := Fin 3 → ℝ
private abbrev Y := Fin 2 → ℝ

private theorem bump_directional_integral_zero (b : ContDiffBump (0 : Y)) (v : Y) :
    (∫ y : Y, fderiv ℝ (b : Y → ℝ) y v) = 0 := by
  let f (y : Y) := fderiv ℝ (b : Y → ℝ) y v
  have hOdd (y : Y) : f (-y) = -f y := by
    have hB : (fun z : Y => b (-z)) = (b : Y → ℝ) := funext b.neg
    have hd := ((b.contDiff (n := 1)).differentiable one_ne_zero (-y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).neg)
    have hL : fderiv ℝ (b : Y → ℝ) y v = -f (-y) := by
      have hComp : ((b : Y → ℝ) ∘ fun z : Y => -z) = (b : Y → ℝ) := hB
      have hDer := congrArg (fun d : Y →L[ℝ] ℝ => d v) hd.fderiv
      simpa only [hComp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.id_apply, map_neg, f] using hDer
    linarith only [hL]
  have hI : (∫ y, f (-y)) = ∫ y, f y := integral_neg_eq_self f volume
  simp_rw [hOdd, integral_neg] at hI
  exact (by linarith only [hI])

private theorem bump_normal_integrals (b : ContDiffBump (0 : ℝ)) :
    (∫ t in Iic (0 : ℝ), deriv (b : ℝ → ℝ) t) = 1 ∧
      (∫ t in Ioi (0 : ℝ), deriv (b : ℝ → ℝ) t) = -1 := by
  have hb : b 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
  exact ⟨by rw [HasCompactSupport.integral_Iic_deriv_eq b.contDiff b.hasCompactSupport, hb],
    by rw [HasCompactSupport.integral_Ioi_deriv_eq b.contDiff b.hasCompactSupport, hb]⟩

set_option maxHeartbeats 900000 in
/-- Weak balance of two constant halfspace fluxes preserves their common normal component. -/
theorem eshelby_halfspace_flux_match (P : (Fin 3 → ℝ) ≃L[ℝ] ((Fin 2 → ℝ) × ℝ))
    (hP : MeasurePreserving P (volume : Measure (Fin 3 → ℝ))
      ((volume : Measure (Fin 2 → ℝ)).prod volume))
    (Fm Fp : Fin 3 → ℝ)
    (hW : ∀ φ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ z, fderiv ℝ φ z (if (P z).2 ≤ 0 then Fm else Fp)) = 0) :
    (P Fm).2 = (P Fp).2 := by
  let θ : ContDiffBump (0 : Y) := ⟨1, 2, by norm_num, by norm_num⟩
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let χ (q : Y × ℝ) := θ q.1 * β q.2
  let φ := χ ∘ P
  have hχ : ContDiff ℝ ∞ χ := (θ.contDiff.comp contDiff_fst).mul (β.contDiff.comp contDiff_snd)
  have hχc : HasCompactSupport χ := by
    let K := tsupport (θ : Y → ℝ) ×ˢ tsupport (β : ℝ → ℝ)
    have hK : IsCompact K := θ.hasCompactSupport.isCompact.prod β.hasCompactSupport.isCompact
    refine HasCompactSupport.intro' hK hK.isClosed fun q hq => ?_
    change ¬(q.1 ∈ tsupport (θ : Y → ℝ) ∧ q.2 ∈ tsupport (β : ℝ → ℝ)) at hq
    rcases not_and_or.mp hq with h | h
    · simp [χ, image_eq_zero_of_notMem_tsupport h]
    · simp [χ, image_eq_zero_of_notMem_tsupport h]
  have hφ : ContDiff ℝ ∞ φ := hχ.comp P.contDiff
  have hφc : HasCompactSupport φ := hχc.comp_homeomorph P.toHomeomorph
  have hPair := hW φ hφ hφc
  let R (q : Y × ℝ) : Y × ℝ := if q.2 ≤ 0 then P Fm else P Fp
  let J (q : Y × ℝ) := fderiv ℝ χ q (R q)
  have hPair' : (∫ q : Y × ℝ, J q ∂(volume : Measure Y).prod volume) = 0 := by
    rw [← hP.integral_comp P.toHomeomorph.measurableEmbedding J]
    change (∫ z : X, J (P z)) = 0
    convert hPair using 2
    funext z
    unfold J φ
    rw [P.comp_right_fderiv, ContinuousLinearMap.comp_apply]
    unfold R
    split <;> rfl
  let M (q : Y × ℝ) := fderiv ℝ χ q (P Fm)
  let N (q : Y × ℝ) := fderiv ℝ χ q (P Fp)
  let L : Set (Y × ℝ) := univ ×ˢ Iic 0
  let Rplus : Set (Y × ℝ) := univ ×ˢ Ioi 0
  let μ := (volume : Measure Y).prod (volume : Measure ℝ)
  have hL : MeasurableSet L := MeasurableSet.prod MeasurableSet.univ measurableSet_Iic
  have hRplus : MeasurableSet Rplus := MeasurableSet.prod MeasurableSet.univ measurableSet_Ioi
  have hχD (v : Y × ℝ) : Continuous (fun q => fderiv ℝ χ q v) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hMI : Integrable M μ :=
    (hχD (P Fm)).integrable_of_hasCompactSupport (HasCompactSupport.fderiv_apply ℝ hχc _)
  have hNI : Integrable N μ :=
    (hχD (P Fp)).integrable_of_hasCompactSupport (HasCompactSupport.fderiv_apply ℝ hχc _)
  have hJN : J = L.indicator M + Rplus.indicator N := by
    funext q
    by_cases hq : q.2 ≤ 0 <;> simp [J, R, L, Rplus, M, N, hq, not_lt_of_ge, lt_of_not_ge]
  have hSeparate (v : Y × ℝ) (q : Y × ℝ) :
      fderiv ℝ χ q v = (fderiv ℝ (θ : Y → ℝ) q.1 v.1) * β q.2 +
        θ q.1 * (deriv (β : ℝ → ℝ) q.2 * v.2) := by
    have hθ := (θ.contDiff (n := 1)).differentiable one_ne_zero q.1
    have hβ := (β.contDiff (n := 1)).differentiable one_ne_zero q.2
    have hA := hθ.hasFDerivAt.comp q (ContinuousLinearMap.fst ℝ Y ℝ).hasFDerivAt
    have hB := hβ.hasDerivAt.hasFDerivAt.comp q (ContinuousLinearMap.snd ℝ Y ℝ).hasFDerivAt
    have hD := hA.mul hB
    rw [show fderiv ℝ χ q = _ from hD.fderiv]
    simp [mul_comm, add_comm]
  have hFace (v : Y × ℝ) (S : Set ℝ) (hS : MeasurableSet S) :
      (∫ q in univ ×ˢ S, fderiv ℝ χ q v ∂μ) =
        (∫ y, θ y) * ((∫ t in S, deriv (β : ℝ → ℝ) t) * v.2) := by
    have hθI : Integrable (θ : Y → ℝ) := θ.continuous.integrable_of_hasCompactSupport θ.hasCompactSupport
    have hβI : Integrable (β : ℝ → ℝ) := β.continuous.integrable_of_hasCompactSupport β.hasCompactSupport
    have hθD : Integrable (fun y : Y => fderiv ℝ (θ : Y → ℝ) y v.1) :=
      (((θ.contDiff (n := 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.fderiv_apply ℝ θ.hasCompactSupport _)
    have hβD : Integrable (deriv (β : ℝ → ℝ)) :=
      ((β.contDiff (n := 1)).continuous_deriv le_rfl).integrable_of_hasCompactSupport β.hasCompactSupport.deriv
    have hOne : IntegrableOn (fun q : Y × ℝ => fderiv ℝ (θ : Y → ℝ) q.1 v.1 * β q.2) (univ ×ˢ S) μ :=
      (hθD.mul_prod hβI).integrableOn
    have hTwo : IntegrableOn (fun q : Y × ℝ => θ q.1 * (deriv (β : ℝ → ℝ) q.2 * v.2)) (univ ×ˢ S) μ :=
      (hθI.mul_prod (hβD.mul_const _)).integrableOn
    simp_rw [hSeparate]
    rw [integral_add hOne hTwo]
    simp only [μ]
    rw [setIntegral_prod_mul (fun y => fderiv ℝ (θ : Y → ℝ) y v.1) (β : ℝ → ℝ),
      setIntegral_prod_mul (θ : Y → ℝ) (fun t => deriv (β : ℝ → ℝ) t * v.2)]
    simp only [setIntegral_univ, bump_directional_integral_zero, zero_mul, zero_add,
      integral_mul_const]
  change (∫ q, J q ∂μ) = 0 at hPair'
  rw [hJN] at hPair'
  change (∫ q, L.indicator M q + Rplus.indicator N q ∂μ) = 0 at hPair'
  rw [integral_add (hMI.indicator hL) (hNI.indicator hRplus), integral_indicator hL,
    integral_indicator hRplus] at hPair'
  change (∫ q in univ ×ˢ Iic (0 : ℝ), fderiv ℝ χ q (P Fm) ∂μ) +
    (∫ q in univ ×ˢ Ioi (0 : ℝ), fderiv ℝ χ q (P Fp) ∂μ) = 0 at hPair'
  obtain ⟨hβm, hβp⟩ := bump_normal_integrals β
  rw [hFace _ _ measurableSet_Iic, hFace _ _ measurableSet_Ioi, hβm, hβp,
    one_mul, neg_one_mul, mul_neg, ← sub_eq_add_neg, ← mul_sub] at hPair'
  have hθ₀ : θ (0 : Y) = 1 := θ.one_of_mem_closedBall (mem_closedBall_self θ.rIn_pos.le)
  have hθPos : 0 < ∫ y : Y, θ y :=
    integral_pos_of_integrable_nonneg_ne_zero θ.continuous
      (θ.continuous.integrable_of_hasCompactSupport θ.hasCompactSupport) θ.nonneg' (by rw [hθ₀]; norm_num)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hPair').resolve_left hθPos.ne')

end Coelestis.Elasticity
