import Coelestis.ContinuumMechanics.ReynoldsFlowMap
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# FL-25 · Reynolds transport for a C¹ material flow

A time integral of the velocity equation can be differentiated in the
material labels on every compact time interval. The resulting integral
equation gives the time derivative of the deformation without mixed second
derivatives of the flow. The Jacobian and moving-domain integral then
satisfy the Reynolds identity. The flow is supplied, with injectivity on the whole domain U,
orientation preservation and an integrable bound for differentiation
under the spatial integral.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open MeasureTheory Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem material_deformation_c1_spatial
    (X : ℝ × E → E) (hX : ContDiff ℝ 1 X) (t : ℝ) (a : E) :
    HasFDerivAt (fun b => X (t, b)) (materialDeformation X t a) a := by
  exact ((hX.differentiable one_ne_zero) (t, a)).hasFDerivAt.comp a
    (hasFDerivAt_prodMk_right t a)

variable [FiniteDimensional ℝ E]

/-- Spatial derivatives of a C¹ flow obey the variational equation. -/
theorem material_deformation_c1_hasDerivAt
    (X : ℝ × E → E) (v : ℝ → E → E)
    (hX : ContDiff ℝ 1 X) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = v t (X (t, a)))
    (t : ℝ) (a e : E) :
    HasDerivAt (fun u => materialDeformation X u a e)
      (fderiv ℝ (v t) (X (t, a)) (materialDeformation X t a e)) t := by
  let F (b : E) (s : ℝ) := v s (X (s, b))
  have hF : ContDiff ℝ 1 (Function.uncurry F) :=
    hv.comp (contDiff_snd.prodMk (hX.comp (contDiff_snd.prodMk contDiff_fst)))
  have hrate (s : ℝ) :
      fderiv ℝ (fun b => F b s) a e =
        fderiv ℝ (v s) (X (s, a)) (materialDeformation X s a e) := by
    have hvs : ContDiff ℝ 1 (v s) := hv.comp (contDiff_const.prodMk contDiff_id)
    exact congrArg (fun L : E →L[ℝ] E => L e)
      (((hvs.differentiable one_ne_zero) _).hasFDerivAt.comp a
        (material_deformation_c1_spatial X hX s a)).fderiv
  have hcontinuous (b : E) : Continuous (F b) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hspatial : Continuous (fun s => fderiv ℝ (fun b => F b s) a) := by
    have hfOn : ContDiffOn ℝ (0 + 1) (Function.uncurry F)
        ((univ : Set E) ×ˢ (univ : Set ℝ)) := by simpa using hF.contDiffOn (s := (univ : Set (E × ℝ)))
    have hd : Continuous (fun x : E × ℝ => fderiv ℝ (fun b => F b x.2) x.1) := by
      simpa [continuousOn_univ] using (hfOn.fderiv_left isOpen_univ).continuousOn
    exact hd.comp (continuous_const.prodMk continuous_id)
  have hprimitive (b : E) (u : ℝ) : (∫ s in 0..u, F b s) = X (u, b) - X (0, b) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => by
      have hd := (((hX.differentiable one_ne_zero) (s, b)).hasFDerivAt.comp s
        (hasFDerivAt_prodMk_left s b)).hasDerivAt
      exact hd.congr_deriv (hflow s b)) ((hcontinuous b).intervalIntegrable _ _)
  have hgradient (u : ℝ) :
      materialDeformation X u a - materialDeformation X 0 a =
        ∫ s in 0..u, fderiv ℝ (fun b => F b s) a := by
    have hset (r s : ℝ) :
        HasFDerivAt (fun b => ∫ y in Ioc r s, F b y)
          (∫ y in Ioc r s, fderiv ℝ (fun b => F b y) a) a := by
      refine hasFDerivAt_integral_of_contDiffOn (u := univ) (k := Icc r s)
        (by simp) isCompact_Icc ?_ Ioc_subset_Icc_self hF.contDiffOn
      exact ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
    have hi := (hset 0 u).sub (hset u 0)
    have hx := (material_deformation_c1_spatial X hX u a).sub
      (material_deformation_c1_spatial X hX 0 a)
    have hi' : HasFDerivAt (fun b => X (u, b) - X (0, b))
        (∫ s in 0..u, fderiv ℝ (fun b => F b s) a) a := by
      rw [← show (fun b => ∫ s in 0..u, F b s) = _ from funext (fun b => hprimitive b u)]
      exact hi
    exact hx.fderiv.symm.trans hi'.fderiv
  have hevolution (u : ℝ) : materialDeformation X u a e =
      (∫ s in 0..u, fderiv ℝ (fun b => F b s) a e) + materialDeformation X 0 a e := by
    have h := congrArg (fun L : E →L[ℝ] E => L e) (hgradient u)
    change _ - _ = (∫ s in 0..u, fderiv ℝ (fun b => F b s) a) e at h
    rw [ContinuousLinearMap.intervalIntegral_apply (hspatial.intervalIntegrable _ _)] at h
    exact sub_eq_iff_eq_add.mp h
  have hc : Continuous (fun s => fderiv ℝ (fun b => F b s) a e) :=
    (ContinuousLinearMap.apply ℝ E e).continuous.comp hspatial
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rw [show (fun u => materialDeformation X u a e) = _ from funext hevolution, ← hrate t]
  exact hd.add_const _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orientation enters change of variables, while Jacobi's evolution also holds
at a singular deformation. -/
theorem material_flow_c1_jacobian_hasDerivAt
    (b : Module.Basis ι ℝ E) (X : ℝ × E → E) (v : ℝ → E → E)
    (hX : ContDiff ℝ 1 X) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = v t (X (t, a)))
    (t : ℝ) (a : E) :
    HasDerivAt (fun u => (materialDeformation X u a).det)
      ((materialDeformation X t a).det * materialFlowDivergence b v t (X (t, a))) t := by
  let F := fun u => LinearMap.toMatrix b b (materialDeformation X u a).toLinearMap
  let L := LinearMap.toMatrix b b (fderiv ℝ (v t) (X (t, a))).toLinearMap
  have hF (i j : ι) : HasDerivAt (fun u => F u i j) ((L * F t) i j) t := by
    let coord := ((Finsupp.lapply i).comp b.repr.toLinearMap).toContinuousLinearMap
    have h := coord.hasFDerivAt.comp_hasDerivAt t
      (material_deformation_c1_hasDerivAt X v hX hv hflow t a (b j))
    have hFun : (fun u => F u i j) =
        (fun u => coord (materialDeformation X u a (b j))) := by
      funext u
      simp only [F, LinearMap.toMatrix_apply, coord, LinearMap.coe_toContinuousLinearMap',
        LinearMap.comp_apply, Finsupp.lapply_apply, LinearEquiv.coe_coe,
        ContinuousLinearMap.coe_coe]
    have hValue : (L * F t) i j =
        coord (fderiv ℝ (v t) (X (t, a)) (materialDeformation X t a (b j))) := by
      simp only [L, F, ← LinearMap.toMatrix_comp, LinearMap.toMatrix_apply, coord,
        LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, Finsupp.lapply_apply,
        LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe]
    rw [hFun, hValue]
    exact h
  have h := material_jacobian_hasDerivAt F L t hF
  simpa only [F, LinearMap.det_toMatrix, L, materialFlowDivergence, mul_comm] using h

/-- Reynolds transport with the geometric identities derived from a single flow. -/
theorem reynolds_transport_of_c1_flow
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) (U : Set E) (hU : MeasurableSet U)
    (X : ℝ × E → E) (v : ℝ → E → E)
    (hX : ContDiff ℝ 1 X) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = v t (X (t, a)))
    (q : ℝ × E → ℝ) (Dq : ℝ × E → (ℝ × E) →L[ℝ] ℝ)
    (hq : ∀ z, HasFDerivAt q (Dq z) z)
    (t₀ : ℝ) (s : Set ℝ) (hs : s ∈ 𝓝 t₀)
    (hinj : ∀ t ∈ s, Set.InjOn (fun a => X (t, a)) U)
    (horient : ∀ t ∈ s, ∀ a ∈ U, 0 ≤ (materialDeformation X t a).det)
    (bound : E → ℝ)
    (hfmeas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable
      (fun a => q (t, X (t, a)) * (materialDeformation X t a).det) (μ.restrict U))
    (hfint : IntegrableOn
      (fun a => q (t₀, X (t₀, a)) * (materialDeformation X t₀ a).det) U μ)
    (hrmeas : AEStronglyMeasurable (fun a =>
      reynoldsMaterialRate q Dq v (materialFlowDivergence b v) t₀ (X (t₀, a)) *
      (materialDeformation X t₀ a).det) (μ.restrict U))
    (hbound : ∀ᵐ a ∂μ.restrict U, ∀ t ∈ s,
      ‖reynoldsMaterialRate q Dq v (materialFlowDivergence b v) t (X (t, a)) *
      (materialDeformation X t a).det‖ ≤ bound a)
    (hbint : IntegrableOn bound U μ) :
    HasDerivAt (fun t => ∫ x in (fun a => X (t, a)) '' U, q (t, x) ∂μ)
      (∫ x in (fun a => X (t₀, a)) '' U,
        reynoldsMaterialRate q Dq v (materialFlowDivergence b v) t₀ x ∂μ) t₀ := by
  have hchange (t : ℝ) (ht : t ∈ s) (g : E → ℝ) :=
    material_volume_change_variables μ U hU (fun a => X (t, a))
      (materialDeformation X t)
      (fun a _ => (material_deformation_c1_spatial X hX t a).hasFDerivWithinAt)
      (hinj t ht) (horient t ht) g
  apply reynolds_material_transport (μ.restrict U)
    (fun t => μ.restrict ((fun a => X (t, a)) '' U))
    (fun t a => X (t, a)) (fun t a => (materialDeformation X t a).det)
    q Dq v (materialFlowDivergence b v) bound t₀ s hs
  · filter_upwards [hs] with t ht
    exact hchange t ht (fun x => q (t, x))
  · exact hchange t₀ (mem_of_mem_nhds hs) _
  · exact Eventually.of_forall fun a t _ => by
      have h := (((hX.differentiable (by norm_num)) (t, a)).hasFDerivAt.comp t
        (hasFDerivAt_prodMk_left t a)).hasDerivAt
      exact h.congr_deriv (hflow t a)
  · exact Eventually.of_forall fun a t _ => hq (t, X (t, a))
  · exact Eventually.of_forall fun a t _ => material_flow_c1_jacobian_hasDerivAt b X v hX hv hflow t a
  · exact hfmeas
  · exact hfint
  · exact hrmeas
  · exact hbound
  · exact hbint

end Coelestis.ContinuumMechanics
