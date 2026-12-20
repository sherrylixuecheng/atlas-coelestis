import CoelestisStatements.Microstructure.CahnHilliardProjectedFlux
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# MK-15 · Flux variation of the periodic primitive length

In one dimension the mean-zero primitive is the periodic negative Sobolev
representative of a mean-zero concentration field. For a conservation law
with zero-mean flux, centered integration of the equation gives precisely
the flux as the time derivative of the representative. Differentiate the
squared spatial norm and normalize. This supplies the length-rate projection
in the coarsening estimate. The spatial energy-length interpolation is
still a separate inequality.
-/

set_option autoImplicit false
open Filter Function Set MeasureTheory
open scoped Topology

namespace Coelestis.Microstructure

private theorem length_integral_deriv {D : ℝ} {F F' : ℝ → ℝ → ℝ}
    (hF : ∀ t, Continuous (F t)) (hF' : Continuous (uncurry F'))
    (hDer : ∀ t x, HasDerivAt (fun s => F s x) (F' t x) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in (0 : ℝ)..D, F s x) (∫ x in (0 : ℝ)..D, F' t x) t := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall t 1 |>.prod (isCompact_uIcc (a := (0 : ℝ)) (b := D)))
    |>.exists_bound_of_continuousOn hF'.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := D) (F := F) (F' := F') (x₀ := t) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds t one_pos)
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF t).intervalIntegrable _ _)
    ((hF'.comp (Continuous.prodMk_right t)).aestronglyMeasurable)
    (ae_of_all _ fun x hx s hs => hC (s, x) ⟨hs, uIoc_subset_uIcc hx⟩)
    intervalIntegrable_const
    (ae_of_all _ fun x _ s _ => hDer s x)).2

/-- Primitive initialized at the left endpoint of a period. -/
noncomputable def chPrimitive (c : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, c t y

/-- Subtract the cell average from the primitive. -/
noncomputable def chCenteredPrimitive (D : ℝ) (c : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  chPrimitive c t x - (∫ y in (0 : ℝ)..D, chPrimitive c t y) / D

/-- The spatial L² norm of the centered primitive. -/
noncomputable def chPrimitiveLength (D : ℝ) (c : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (∫ x in (0 : ℝ)..D, chCenteredPrimitive D c t x ^ 2)

private theorem continuous_primitive {c : ℝ → ℝ → ℝ} (hc : Continuous (uncurry c)) :
    Continuous (uncurry (chPrimitive c)) := by
  let F := fun tx : ℝ × ℝ => fun y : ℝ => c tx.1 (y * tx.2)
  have hcF : Continuous (uncurry F) := by
    change Continuous (fun z : (ℝ × ℝ) × ℝ => uncurry c (z.1.1, z.2 * z.1.2))
    fun_prop
  have h := continuous_parametric_integral_of_continuous (μ := volume) hcF
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have hEq (z : ℝ × ℝ) : uncurry (chPrimitive c) z =
      z.2 * (∫ y in Icc (0 : ℝ) 1, F z y) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    change (∫ x in (0 : ℝ)..z.2, c z.1 x) =
      z.2 * (∫ y in (0 : ℝ)..1, c z.1 (y * z.2))
    simpa [smul_eq_mul] using (intervalIntegral.smul_integral_comp_mul_right
      (a := (0 : ℝ)) (b := 1) (c z.1) z.2).symm
  rw [funext hEq]
  exact continuous_snd.mul h

/-- The centered primitive evolves by the flux before any normalization. -/
theorem ch_centered_primitive_time_deriv
    (D : ℝ) (hD : 0 < D) (c ct j : ℝ → ℝ → ℝ)
    (hc : Continuous (uncurry c)) (hct : Continuous (uncurry ct)) (hj : Continuous (uncurry j))
    (hTime : ∀ t x, HasDerivAt (fun s => c s x) (ct t x) t)
    (hSpace : ∀ t x, HasDerivAt (j t) (ct t x) x)
    (hMean : ∀ t, (∫ x in (0 : ℝ)..D, j t x) = 0)
    (t x : ℝ) :
    HasDerivAt (fun s => chCenteredPrimitive D c s x) (j t x) t := by
  have hPrim (t x) : HasDerivAt (fun s => chPrimitive c s x) (j t x - j t 0) t := by
    have h := length_integral_deriv (D := x) (fun s => hc.comp (Continuous.prodMk_right s))
      hct hTime t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hSpace t y)
      ((hct.comp (Continuous.prodMk_right t)).intervalIntegrable _ _)] at h
    exact h
  have hPcont := continuous_primitive hc
  have hA := length_integral_deriv (D := D) (fun s => hPcont.comp (Continuous.prodMk_right s))
    (show Continuous (uncurry (fun s y => j s y - j s 0)) by fun_prop) hPrim t
  have hA' : HasDerivAt (fun s => (∫ y in (0 : ℝ)..D, chPrimitive c s y) / D) (-j t 0) t := by
    apply (hA.div_const D).congr_deriv
    have hjt : Continuous (j t) := hj.comp (Continuous.prodMk_right t)
    rw [intervalIntegral.integral_sub (hjt.intervalIntegrable _ _)
      intervalIntegrable_const, hMean, intervalIntegral.integral_const]
    simp only [sub_zero, zero_sub, smul_eq_mul]
    field_simp [hD.ne']
  exact ((hPrim t x).sub hA').congr_deriv (by ring)

set_option maxHeartbeats 1200000 in
/-- Nonzero primitive length has a normalized projection as its time derivative. -/
theorem ch_primitive_length_projection
    (D : ℝ) (hD : 0 < D) (c ct j : ℝ → ℝ → ℝ)
    (hc : Continuous (uncurry c)) (hct : Continuous (uncurry ct)) (hj : Continuous (uncurry j))
    (hTime : ∀ t x, HasDerivAt (fun s => c s x) (ct t x) t)
    (hSpace : ∀ t x, HasDerivAt (j t) (ct t x) x)
    (hMean : ∀ t, (∫ x in (0 : ℝ)..D, j t x) = 0)
    (t : ℝ) (hL : 0 < chPrimitiveLength D c t) :
    let g := fun x => chCenteredPrimitive D c t x / chPrimitiveLength D c t
    Continuous g ∧ (∫ x in (0 : ℝ)..D, g x ^ 2) = 1 ∧
      HasDerivAt (chPrimitiveLength D c) (∫ x in (0 : ℝ)..D, j t x * g x) t := by
  let V := chCenteredPrimitive D c
  let L := chPrimitiveLength D c
  have hVcont : Continuous (uncurry V) := by
    have hP := continuous_primitive hc
    have hA : Continuous (fun s => ∫ y in Icc (0 : ℝ) D, chPrimitive c s y) :=
      continuous_parametric_integral_of_continuous (μ := volume) hP isCompact_Icc
    have hA' : Continuous (fun s => ∫ y in (0 : ℝ)..D, chPrimitive c s y) := by
      simp_rw [intervalIntegral.integral_of_le hD.le, ← integral_Icc_eq_integral_Ioc]
      exact hA
    exact hP.sub (((hA'.div_const D).comp continuous_fst))
  have hVc (s : ℝ) : Continuous (V s) := by
    change Continuous (uncurry V ∘ fun x : ℝ => (s, x))
    exact hVcont.comp (continuous_const.prodMk continuous_id)
  have hS := length_integral_deriv (D := D) (fun s => (hVc s).pow 2)
    (show Continuous (uncurry (fun s x => 2 * (j s x * V s x))) from
      continuous_const.mul (hj.mul hVcont))
    (fun s x => ((ch_centered_primitive_time_deriv D hD c ct j hc hct hj hTime hSpace hMean s x).pow
      2).congr_deriv (by simp [V, mul_assoc, mul_comm, mul_left_comm])) t
  have hsq : L t ^ 2 = ∫ x in (0 : ℝ)..D, V t x ^ 2 :=
    Real.sq_sqrt (intervalIntegral.integral_nonneg_of_forall hD.le (fun _ => sq_nonneg _))
  have hne : (∫ x in (0 : ℝ)..D, V t x ^ 2) ≠ 0 := by
    rw [← hsq]
    exact pow_ne_zero _ hL.ne'
  change Continuous (fun x => V t x / L t) ∧ _ ∧ _
  refine ⟨(hVc t).div_const _, ?_, ?_⟩
  · simp_rw [div_pow, div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const, ← hsq, mul_inv_cancel₀ (pow_ne_zero _ hL.ne')]
  · apply (hS.sqrt hne).congr_deriv
    rw [intervalIntegral.integral_const_mul]
    change 2 * (∫ x in (0 : ℝ)..D, j t x * V t x) / (2 * L t) = _
    simp_rw [mul_div_assoc, div_eq_mul_inv]
    change 2 * ((∫ x in (0 : ℝ)..D, j t x * V t x) * (2 * L t)⁻¹) =
      ∫ x in (0 : ℝ)..D, j t x * (V t x * (L t)⁻¹)
    simp_rw [← mul_assoc (j t _) (V t _) ((L t)⁻¹)]
    rw [intervalIntegral.integral_mul_const]
    field_simp [hL.ne'] <;> ring

set_option maxHeartbeats 1200000 in
/-- The coarsening lower bound with the actual primitive length, conditional
on the remaining spatial energy-length interpolation. -/
theorem cahnHilliard_primitive_coarsening {D T κ : ℝ} (hD : 0 < D) (hT : 0 ≤ T)
    {c : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hC : ContDiff ℝ 4 (uncurry c)) (hf : ContDiff ℝ 3 f)
    (hPer : ∀ t x, c t (x + D) = c t x)
    (hPDE : ∀ t x, deriv (fun s => c s x) t =
      deriv (deriv (Coelestis.PhaseTransformations.cahnHilliardPotential f κ c t)) x)
    (hPot : ∀ t, Differentiable ℝ (Coelestis.PhaseTransformations.cahnHilliardPotential f κ c t))
    (hPotEnd : ∀ t, Coelestis.PhaseTransformations.cahnHilliardPotential f κ c t D =
      Coelestis.PhaseTransformations.cahnHilliardPotential f κ c t 0)
    (hFlux : ∀ t, Differentiable ℝ
      (deriv (Coelestis.PhaseTransformations.cahnHilliardPotential f κ c t)))
    (hCJ : Continuous (uncurry (fun t => deriv
      (Coelestis.PhaseTransformations.cahnHilliardPotential f κ c t))))
    (hCt : Continuous (uncurry (fun t => deriv (deriv
      (Coelestis.PhaseTransformations.cahnHilliardPotential f κ c t)))))
    (hE : ∀ t ∈ Icc 0 T, 0 < Coelestis.PhaseTransformations.cahnHilliardEnergy f κ D c t)
    (hInt : ∀ t ∈ Icc 0 T, 1 ≤ Coelestis.PhaseTransformations.cahnHilliardEnergy f κ D c t *
      chPrimitiveLength D c t)
    (hlong : 128 * chPrimitiveLength D c 0 ^ 3 ≤ 3 * T) :
    3 * T / 128 ≤ (∫ t in (0 : ℝ)..T,
      Coelestis.PhaseTransformations.cahnHilliardEnergy f κ D c t ^ 2) ^ 3 := by
  let j := fun t => deriv (Coelestis.PhaseTransformations.cahnHilliardPotential f κ c t)
  let ct := fun t => deriv (j t)
  let g := fun t x => chCenteredPrimitive D c t x / chPrimitiveLength D c t
  have hj (t : ℝ) : Continuous (j t) := by
    change Continuous (uncurry j ∘ fun x : ℝ => (t, x))
    exact hCJ.comp (continuous_const.prodMk continuous_id)
  have hMean (t) : (∫ x in (0 : ℝ)..D, j t x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hPot t x).hasDerivAt) ((hj t).intervalIntegrable _ _), hPotEnd, sub_self]
  have hTime (t x : ℝ) : HasDerivAt (fun s => c s x) (ct t x) t := by
    have hd : Differentiable ℝ (fun s => c s x) :=
      (hC.differentiable (by norm_num)).comp (differentiable_id.prodMk (differentiable_const x))
    exact (hd t).hasDerivAt.congr_deriv (hPDE t x)
  have hpos (t) (ht : t ∈ Icc 0 T) : 0 < chPrimitiveLength D c t := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (hE t ht).le h
    linarith [hInt t ht]
  have hP (t) (ht : t ∈ Icc 0 T) :=
    ch_primitive_length_projection D hD c ct j hC.continuous hCt hCJ hTime
      (fun t x => (hFlux t x).hasDerivAt) hMean t (hpos t ht)
  exact cahnHilliard_projected_coarsening hD hT hC hf hPer hPDE (chPrimitiveLength D c) g
    (fun t _ => hj t) (fun t ht => (hP t ht).1)
    (fun t ht => (hP t ht).2.1.le) (fun t ht => (hP t ht).2.2) hE hInt hlong

end Coelestis.Microstructure
