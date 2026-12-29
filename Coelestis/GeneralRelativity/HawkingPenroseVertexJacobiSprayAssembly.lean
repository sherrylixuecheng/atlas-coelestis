import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.GeodesicVariation
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Variation.NullChart
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NullIndex

/-!
# GR-14 · Vertex Jacobi equation from the geodesic spray

Linearize the actual spray and read its derivative in a tangent chart.
The Christoffel and curvature formulas give intrinsic covariant
differentiation along the ray. The Gauss lemma gives transversality
from the initial angular orthogonality. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set MeasureTheory Filter Bundle Manifold
open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Interval Topology Manifold ContDiff ENNReal

namespace Coelestis.GeneralRelativity

section CoordinateJacobi

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option synthInstance.maxHeartbeats 100000 in
/-- The coordinate Jacobi equation obtained from the linearized geodesic
    equation. The coordinate representative of the first covariant derivative is
    `w + Γ(T,y)`; differentiating it requires only the first derivative of Γ. -/
theorem hawking_penrose_hasDerivWithinAt_coordinate_jacobi
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {x T y w : ℝ → V} {t : ℝ} {s : Set ℝ}
    (hSymm : ∀ᶠ z in 𝓝 (x t), ∀ u v, g z u v = g z v u)
    (hΓ : DifferentiableAt ℝ (christoffel g) (x t))
    (hx : HasDerivWithinAt x (T t) s t)
    (hT : HasDerivWithinAt T (-christoffel g (x t) (T t) (T t)) s t)
    (hy : HasDerivWithinAt y (w t) s t)
    (hw : HasDerivWithinAt w
      (-(fderiv ℝ (christoffel g) (x t) (y t) (T t) (T t)) -
        christoffel g (x t) (w t) (T t) - christoffel g (x t) (T t) (w t)) s t) :
    HasDerivWithinAt (fun u ↦ w u + christoffel g (x u) (T u) (y u))
      (-christoffel g (x t) (T t) (w t + christoffel g (x t) (T t) (y t)) -
        riemannInChartLM g (x t) (T t) (T t) (y t)) s t := by
  have hΓx : HasDerivWithinAt (fun u ↦ christoffel g (x u))
      (fderiv ℝ (christoffel g) (x t) (T t)) s t := by
    change HasDerivWithinAt ((christoffel g) ∘ x) _ s t
    have hC := hΓ.hasFDerivAt.comp_hasFDerivWithinAt t hx.hasFDerivWithinAt
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hC.hasDerivWithinAt
  have hCalc := hw.add ((hΓx.clm_apply hT).clm_apply hy)
  convert hCalc using 1
  simp only [riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk, add_apply, map_add,
    map_neg, neg_apply]
  rw [fderiv_christoffel_comm hSymm (T t) (T t) (y t),
    christoffel_comm hSymm (christoffel g (x t) (T t) (T t)) (y t),
    christoffel_comm hSymm (w t) (T t),
    christoffel_comm hSymm (T t) (y t)]
  abel

/-- The coordinate Jacobi equation obtained from the linearized geodesic
    equation. The coordinate representative of the first covariant derivative is
    `w + Γ(T,y)`; differentiating it requires only the first derivative of Γ. -/
theorem hawking_penrose_hasDerivAt_coordinate_jacobi
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {x T y w : ℝ → V} {t : ℝ}
    (hSymm : ∀ᶠ z in 𝓝 (x t), ∀ u v, g z u v = g z v u)
    (hΓ : DifferentiableAt ℝ (christoffel g) (x t))
    (hx : HasDerivAt x (T t) t)
    (hT : HasDerivAt T (-christoffel g (x t) (T t) (T t)) t)
    (hy : HasDerivAt y (w t) t)
    (hw : HasDerivAt w
      (-(fderiv ℝ (christoffel g) (x t) (y t) (T t) (T t)) -
        christoffel g (x t) (w t) (T t) - christoffel g (x t) (T t) (w t)) t) :
    HasDerivAt (fun s ↦ w s + christoffel g (x s) (T s) (y s))
      (-christoffel g (x t) (T t) (w t + christoffel g (x t) (T t) (y t)) -
        riemannInChartLM g (x t) (T t) (T t) (y t)) t := by
  exact (hawking_penrose_hasDerivWithinAt_coordinate_jacobi hSymm hΓ
    hx.hasDerivWithinAt hT.hasDerivWithinAt hy.hasDerivWithinAt hw.hasDerivWithinAt).hasDerivAt
      univ_mem

end CoordinateJacobi

section SprayInChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 3 M] [BoundarylessManifold I M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- The fibre component of the actual geodesic spray in a fixed induced
    tangent chart is minus the Christoffel quadratic form in its velocity. -/
theorem hawking_penrose_snd_geodesicSpray_in_chart
    (hcov : cov.IsPseudoLeviCivitaConnection) (ξ₀ : TangentBundle I M) {z : E × E}
    (hz : z ∈ (extChartAt I.tangent ξ₀).target) :
    (VectorField.writtenInExtChartAt I.tangent ξ₀ cov.geodesicSpray z).2 =
      -christoffel (metricInChart I ξ₀.proj) z.1 z.2 z.2 := by
  let ψ := extChartAt I.tangent ξ₀
  let ζ := ψ.symm z
  have hζs : ζ ∈ ψ.source := ψ.map_target hz
  have hζc : ζ ∈ (chartAt (ModelProd H E) ξ₀).source := by
    rwa [← extChartAt_source (I := I.tangent)]
  have hb : ζ.proj ∈ (chartAt H ξ₀.proj).source := (TangentBundle.mem_chart_source_iff ζ ξ₀).1 hζc
  let e := trivializationAt E (TangentSpace I) ξ₀.proj
  have he : ζ.proj ∈ e.baseSet := by simpa [e] using hb
  have hChart : ψ ζ = z := ψ.right_inv hz
  have hBase : extChartAt I ξ₀.proj ζ.proj = z.1 :=
    (congrArg Prod.fst (extChartAt_totalSpace_apply (IB := I) (p := ξ₀) (x := ζ) hb)).symm.trans
      (congrArg Prod.fst hChart)
  have hFiber : e.continuousLinearMapAt ℝ ζ.proj ζ.2 = z.2 :=
    (e.continuousLinearMapAt_apply_of_mem (R := ℝ) he ζ.2).trans
      ((extChartAt_totalSpace_apply_snd (IB := I) ξ₀ ζ).symm.trans (congrArg Prod.snd hChart))
  let σ (x : M) := e.symmL ℝ x z.2
  let S (x : M) : TangentBundle I M := ⟨x, σ x⟩
  have hσAt : σ ζ.proj = ζ.2 := by
    change e.symmL ℝ ζ.proj z.2 = ζ.2
    rw [← hFiber, e.symmL_continuousLinearMapAt (R := ℝ) he]
  have hSAt : S ζ.proj = ζ := (congrArg (TotalSpace.mk' E ζ.proj) hσAt).trans (TotalSpace.eta ζ)
  have hσ : MDifferentiableAt I I.tangent S ζ.proj := by
    have hs : ContMDiffAt I I.tangent 1 S ζ.proj := (e.contMDiffAt_section_iff he).2
      (contMDiffAt_const.congr_of_eventuallyEq (by
        filter_upwards [e.open_baseSet.mem_nhds he] with x hx
        change (e ⟨x, e.symmL ℝ x z.2⟩).2 = z.2
        rw [e.symmL_apply hx, e.apply_mk_symm hx]))
    exact hs.mdifferentiableAt one_ne_zero
  let read (v : TangentBundle I M) := (ψ v).2
  have hψ := mdifferentiableAt_extChartAt (I := I.tangent) hζc
  have hReadDeriv : HasMFDerivAt I.tangent 𝓘(ℝ, E) read ζ
      ((ContinuousLinearMap.snd ℝ E E).comp (mfderiv I.tangent 𝓘(ℝ, E × E) ψ ζ)) :=
    (hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_snd (p := ψ ζ))).comp ζ hψ.hasMFDerivAt
  have hRead := hReadDeriv.mdifferentiableAt
  have hReadMap := hReadDeriv.mfderiv
  let minus (u v : E × E) : E × E := u - v
  have hLift : (cov.geodesicSpray ζ : E × E) =
      minus (mfderiv I I.tangent S ζ.proj ζ.2) (Bundle.verticalAt (IB := I) ζ (cov σ ζ.proj ζ.2)) := by
    have hh := cov.horizontalLift_eq (σ := σ) hσ ζ.2
    change (cov.horizontalLift (S ζ.proj) ζ.2 : E × E) =
      minus (mfderiv I I.tangent S ζ.proj ζ.2)
        (Bundle.verticalAt (IB := I) (S ζ.proj) (cov σ ζ.proj ζ.2)) at hh
    rw [hSAt] at hh
    exact hh
  have hConstant : mfderiv I.tangent 𝓘(ℝ, E) read ζ (mfderiv I I.tangent S ζ.proj ζ.2) = 0 := by
    have hAt := mfderiv_comp_apply_of_eq ζ.proj hRead hσ hSAt ζ.2
    have hEq : (read ∘ S) =ᶠ[𝓝 ζ.proj] fun _ ↦ z.2 := by
      filter_upwards [e.open_baseSet.mem_nhds he] with x hx
      change (ψ ⟨x, σ x⟩).2 = z.2
      rw [extChartAt_totalSpace_apply_snd (IB := I)]
      change (e ⟨x, e.symmL ℝ x z.2⟩).2 = z.2
      rw [e.symmL_apply hx, e.apply_mk_symm hx]
    exact hAt.symm.trans (by
      rw [hEq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, E)), mfderiv_const,
        ContinuousLinearMap.comp_zero, zero_apply]
      rfl)
  have hVertical (w : TangentSpace I ζ.proj) :
      mfderiv I.tangent 𝓘(ℝ, E) read ζ (Bundle.verticalAt (IB := I) ζ w) =
        e.continuousLinearMapAt ℝ ζ.proj w := by
    let e₀ := trivializationAt E (TangentSpace I) ζ.proj
    let slot (c : E) : TangentBundle I M := ⟨ζ.proj, e₀.symm ζ.proj c⟩
    let w₀ := (e₀ ζ).2
    have he₀ := mem_baseSet_trivializationAt E (TangentSpace I) ζ.proj
    have hSlot : slot w₀ = ζ :=
      (congrArg (TotalSpace.mk' E ζ.proj) (e₀.symm_apply_apply_mk he₀ ζ.2)).trans (TotalSpace.eta ζ)
    have hSlotDiff := Bundle.hasMFDerivAt_fiberInclusion (IB := I) (E := TangentSpace I) ζ.proj w₀
    have hAt := mfderiv_comp_apply_of_eq w₀ hRead hSlotDiff.mdifferentiableAt hSlot
      (e₀.continuousLinearMapAt ℝ ζ.proj w)
    rw [hSlotDiff.mfderiv] at hAt
    have hEq : read ∘ slot = (e.continuousLinearMapAt ℝ ζ.proj).comp (e₀.symmL ℝ ζ.proj) := by
      funext c
      change (ψ (slot c)).2 = e.continuousLinearMapAt ℝ ζ.proj (e₀.symmL ℝ ζ.proj c)
      rw [extChartAt_totalSpace_apply_snd (IB := I),
        e.continuousLinearMapAt_apply_of_mem (R := ℝ) he, e₀.symmL_apply he₀]
    let L := (e.continuousLinearMapAt ℝ ζ.proj).comp (e₀.symmL ℝ ζ.proj)
    have hLinearF : HasFDerivAt (fun c : E ↦ L c) L w₀ := L.hasFDerivAt
    have hLinear := hLinearF.hasMFDerivAt.mfderiv
    rw [hEq, hLinear] at hAt
    change (e.continuousLinearMapAt ℝ ζ.proj)
        (e₀.symmL ℝ ζ.proj (e₀.continuousLinearMapAt ℝ ζ.proj w)) =
      mfderiv I.tangent 𝓘(ℝ, E) read ζ
        (ContinuousLinearMap.inr ℝ E E (e₀.continuousLinearMapAt ℝ ζ.proj w)) at hAt
    rw [e₀.symmL_continuousLinearMapAt (R := ℝ) he₀] at hAt
    exact hAt.symm
  have hWritten : VectorField.writtenInExtChartAt I.tangent ξ₀ cov.geodesicSpray z =
      mfderiv I.tangent 𝓘(ℝ, E × E) ψ ζ (cov.geodesicSpray ζ) := by
    change _ = mfderiv I.tangent 𝓘(ℝ, E × E) (extChartAt I.tangent ξ₀) ζ _
    rw [(hasMFDerivAt_extChartAt hζc).mfderiv, mfderiv_chartAt_eq_tangentCoordChange hζc]
    rfl
  have hCoeff := cov.connectionCoeff_apply_eq_cov hb he z.2 z.2
  have hOpen := BoundarylessManifold.isOpen_extChartAt_target (J := I) ξ₀.proj
  have hsrc : ζ.proj ∈ (extChartAt I ξ₀.proj).source := by rwa [extChartAt_source]
  have hC := hcov.connectionCoeff_eq_christoffel_of_mem_interior
    (x₀ := ξ₀.proj) (z := extChartAt I ξ₀.proj ζ.proj)
    (by rw [hOpen.interior_eq]; exact (extChartAt I ξ₀.proj).map_source hsrc)
  rw [hBase] at hC hCoeff
  rw [hC] at hCoeff
  change christoffel (metricInChart I ξ₀.proj) z.1 z.2 z.2 =
    e.continuousLinearMapAt ℝ ζ.proj (cov σ ζ.proj (σ ζ.proj)) at hCoeff
  rw [hσAt] at hCoeff
  rw [hWritten]
  change ((ContinuousLinearMap.snd ℝ E E).comp (mfderiv I.tangent 𝓘(ℝ, E × E) ψ ζ))
    (cov.geodesicSpray ζ) = _
  rw [← hReadMap, hLift]
  let readL : E × E →L[ℝ] E := mfderiv I.tangent 𝓘(ℝ, E) read ζ
  let dS : E × E := mfderiv I I.tangent S ζ.proj ζ.2
  let dV : E × E := Bundle.verticalAt (IB := I) ζ (cov σ ζ.proj ζ.2)
  have hReadS : readL dS = 0 := hConstant
  have hReadV : readL dV = christoffel (metricInChart I ξ₀.proj) z.1 z.2 z.2 :=
    (hVertical _).trans hCoeff.symm
  exact (readL.map_sub dS dV).trans (by rw [hReadS, hReadV, zero_sub])

/-- The derivative of the fibre component of the actual geodesic spray
    in the chart at its initial tangent event. -/
theorem hawking_penrose_snd_linearized_geodesicSpray
    (hcov : cov.IsPseudoLeviCivitaConnection) (ξ₀ : TangentBundle I M) (w : E × E)
    (hΓ : DifferentiableAt ℝ (christoffel (metricInChart I ξ₀.proj))
      (extChartAt I.tangent ξ₀ ξ₀).1) :
    let z := extChartAt I.tangent ξ₀ ξ₀
    let Γ := christoffel (metricInChart I ξ₀.proj)
    (fderivWithin ℝ (VectorField.writtenInExtChartAt I.tangent ξ₀ cov.geodesicSpray)
      (range I.tangent) z w).2 =
        -(fderiv ℝ Γ z.1 w.1 z.2 z.2) - Γ z.1 w.2 z.2 - Γ z.1 z.2 w.2 := by
  let z := extChartAt I.tangent ξ₀ ξ₀
  let Γ := christoffel (metricInChart I ξ₀.proj)
  let S (q : E × E) := (q.2, -Γ q.1 q.2 q.2)
  let W := VectorField.writtenInExtChartAt I.tangent ξ₀ cov.geodesicSpray
  have hEq (q : E × E) (hq : q ∈ (extChartAt I.tangent ξ₀).target) : W q = S q :=
    Prod.ext (cov.fst_writtenInExtChartAt_geodesicSpray ξ₀ hq)
      (hawking_penrose_snd_geodesicSpray_in_chart hcov ξ₀ hq)
  have hΓ' := hΓ.hasFDerivAt.comp z (hasFDerivAt_fst (p := z))
  have hsnd : HasFDerivAt (Prod.snd : E × E → E) (ContinuousLinearMap.snd ℝ E E) z :=
    hasFDerivAt_snd
  have hS := hsnd.prodMk (((hΓ'.clm_apply hsnd).clm_apply hsnd).neg)
  have hz := mem_extChartAt_target (I := I.tangent) ξ₀
  have hWithin := hS.hasFDerivWithinAt.congr_of_eventuallyEq
    (eventually_of_mem (extChartAt_target_mem_nhdsWithin ξ₀) hEq) (hEq z hz)
  have hDerivative := hWithin.fderivWithin (I.tangent.uniqueDiffOn _ (extChartAt_target_subset_range _ hz))
  change (fderivWithin ℝ W (range I.tangent) z w).2 = _
  rw [hDerivative]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Function.comp_apply]
  change -(Γ z.1 z.2 w.2 + (Γ z.1 w.2 z.2 + fderiv ℝ Γ z.1 w.1 z.2 z.2)) =
    -(fderiv ℝ Γ z.1 w.1 z.2 z.2) - Γ z.1 w.2 z.2 - Γ z.1 z.2 w.2
  abel

private theorem geodesic_variation_first_coordinate_eventually
    {Φ : ℝ → ℝ → TangentBundle I M} {A : Set ℝ} {s₀ a b t : ℝ}
    (hs₀ : s₀ ∈ A) (ht : t ∈ Icc a b)
    (hΦ : ∀ᶠ s in 𝓝[A] s₀, IsMIntegralCurveOn (Φ s) cov.geodesicSpray (Icc a b))
    {Z : ℝ → ℝ →L[ℝ] E × E}
    (hZ' : ∀ᶠ τ in 𝓝[Icc a b] t, ∀ h : ℝ, HasDerivWithinAt (fun u ↦ Z u h)
      (fderivWithin ℝ (VectorField.writtenInExtChartAt I.tangent (Φ s₀ t) cov.geodesicSpray)
        (range I.tangent) (extChartAt I.tangent (Φ s₀ t) (Φ s₀ τ)) (Z τ h)) (Icc a b) τ) :
    ∀ᶠ τ in 𝓝[Icc a b] t, HasDerivWithinAt (fun u ↦ (Z u 1).1) (Z τ 1).2 (Icc a b) τ := by
  let ξ := Φ s₀ t
  let ψ := extChartAt I.tangent ξ
  let W := VectorField.writtenInExtChartAt I.tangent ξ cov.geodesicSpray
  have hΦ₀ := hΦ.self_of_nhdsWithin hs₀
  obtain ⟨O, hO, hAtO, hDiff⟩ :=
    (VectorField.contDiffWithinAt_writtenInExtChartAt (n := 1)
      (cov.contMDiff_geodesicSpray_one ξ)).contDiffOn' le_rfl (by simp)
  have hAtTarget := mem_extChartAt_target (I := I.tangent) ξ
  rw [insert_eq_of_mem (extChartAt_target_subset_range ξ hAtTarget)] at hDiff
  have hChartCont : ContinuousWithinAt (ψ ∘ Φ s₀) (Icc a b) t :=
    (continuousAt_extChartAt (I := I.tangent) ξ).comp_continuousWithinAt (hΦ₀.continuousWithinAt ht)
  have hNearO : ∀ᶠ τ in 𝓝[Icc a b] t, ψ (Φ s₀ τ) ∈ O :=
    hChartCont.preimage_mem_nhdsWithin (hO.mem_nhds hAtO)
  have hNearS : ∀ᶠ τ in 𝓝[Icc a b] t, Φ s₀ τ ∈ ψ.source :=
    (hΦ₀.continuousWithinAt ht).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source ξ).mem_nhds (mem_extChartAt_source ξ))
  filter_upwards [hZ', hNearO, hNearS] with τ hZτ hτO hτS
  let z := ψ (Φ s₀ τ)
  have hz : z ∈ ψ.target := ψ.map_source hτS
  have hzR := extChartAt_target_subset_range ξ hz
  have hu := I.tangent.uniqueDiffOn _ hzR
  have hWD : DifferentiableWithinAt ℝ W (range I.tangent) z :=
    (hDiff.differentiableOn one_ne_zero z ⟨hzR, hτO⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hτO)))
  have hEq : (fun q ↦ (W q).1) =ᶠ[𝓝[range I.tangent] z] (fun q ↦ q.2) :=
    eventually_of_mem (extChartAt_target_mem_nhdsWithin_of_mem hz)
      (fun q hq ↦ cov.fst_writtenInExtChartAt_geodesicSpray ξ hq)
  have hFst : (fderivWithin ℝ W (range I.tangent) z (Z τ 1)).1 = (Z τ 1).2 := by
    change ((ContinuousLinearMap.fst ℝ E E).comp (fderivWithin ℝ W (range I.tangent) z)) (Z τ 1) = _
    rw [← fderivWithin.fst hu hWD,
      hEq.fderivWithin_eq (cov.fst_writtenInExtChartAt_geodesicSpray ξ hz),
      (hasFDerivAt_snd.hasFDerivWithinAt).fderivWithin hu]
    rfl
  have hm := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt τ (hZτ 1)
  change HasDerivWithinAt (fun u ↦ (Z u 1).1)
    (fderivWithin ℝ W (range I.tangent) z (Z τ 1)).1 (Icc a b) τ at hm
  rw [hFst] at hm
  exact hm

/-- For the pinned variational derivative of an actual geodesic spray family,
    both coordinates satisfy the linearized Christoffel system in the
    induced chart fixed at the observation event. -/
theorem hawking_penrose_geodesic_variation_linearized_chart_system
    {Φ : ℝ → ℝ → TangentBundle I M} {A : Set ℝ} {s₀ a b t : ℝ}
    (hcov : cov.IsPseudoLeviCivitaConnection) (hs₀ : s₀ ∈ A) (ht : t ∈ Icc a b)
    (hΦ : ∀ᶠ s in 𝓝[A] s₀, IsMIntegralCurveOn (Φ s) cov.geodesicSpray (Icc a b))
    (hd : ∀ τ ∈ Icc a b, MDifferentiableWithinAt 𝓘(ℝ) I.tangent (fun s ↦ Φ s τ) A s₀)
    (hΓ : DifferentiableAt ℝ (christoffel (metricInChart I (Φ s₀ t).proj))
      (extChartAt I.tangent (Φ s₀ t) (Φ s₀ t)).1) :
    let ξ := Φ s₀ t
    let z := extChartAt I.tangent ξ ξ
    let Γ := christoffel (metricInChart I ξ.proj)
    ∃ Z : ℝ → ℝ →L[ℝ] E × E,
      (∀ᶠ τ in 𝓝[Icc a b] t,
        HasFDerivWithinAt (fun s ↦ extChartAt I.tangent ξ (Φ s τ)) (Z τ) A s₀) ∧
      (∀ᶠ τ in 𝓝[Icc a b] t, HasDerivWithinAt (fun u ↦ (Z u 1).1) (Z τ 1).2 (Icc a b) τ) ∧
      HasDerivWithinAt (fun τ ↦ (Z τ 1).2)
        (-(fderiv ℝ Γ z.1 (Z t 1).1 z.2 z.2) -
          Γ z.1 (Z t 1).2 z.2 - Γ z.1 z.2 (Z t 1).2) (Icc a b) t := by
  letI : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  obtain ⟨Z, hZ, hZ'⟩ := IsMIntegralCurveOn.exists_hasFDerivWithinAt_extChartAt_variational
    hs₀ ht (cov.contMDiff_geodesicSpray_one _) hΦ hd
  have hDeriv := hZ'.self_of_nhdsWithin ht 1
  have hRight := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t hDeriv
  refine ⟨Z, hZ, geodesic_variation_first_coordinate_eventually hs₀ ht hΦ hZ', ?_⟩
  simpa only [Function.comp_def, ContinuousLinearMap.coe_snd',
      hawking_penrose_snd_linearized_geodesicSpray hcov (Φ s₀ t) (Z t 1) hΓ] using hRight

/-- The actual variational derivative of a geodesic spray family satisfies
    the coordinate Jacobi equation at the observation event. No twice
    differentiable two-parameter geodesic variation is required. -/
theorem hawking_penrose_geodesic_variation_coordinate_jacobi
    {Φ : ℝ → ℝ → TangentBundle I M} {A : Set ℝ} {s₀ a b t : ℝ}
    (hcov : cov.IsPseudoLeviCivitaConnection) (hs₀ : s₀ ∈ A) (ht : t ∈ Icc a b)
    (hΦ : ∀ᶠ s in 𝓝[A] s₀, IsMIntegralCurveOn (Φ s) cov.geodesicSpray (Icc a b))
    (hd : ∀ τ ∈ Icc a b, MDifferentiableWithinAt 𝓘(ℝ) I.tangent (fun s ↦ Φ s τ) A s₀)
    (hΓ : DifferentiableAt ℝ (christoffel (metricInChart I (Φ s₀ t).proj))
      (extChartAt I.tangent (Φ s₀ t) (Φ s₀ t)).1) :
    let ξ := Φ s₀ t
    let X := fun τ ↦ (extChartAt I.tangent ξ (Φ s₀ τ)).1
    let T := fun τ ↦ (extChartAt I.tangent ξ (Φ s₀ τ)).2
    let g := metricInChart I ξ.proj
    let Γ := christoffel g
    ∃ Z : ℝ → ℝ →L[ℝ] E × E,
      (∀ᶠ τ in 𝓝[Icc a b] t,
        HasFDerivWithinAt (fun s ↦ extChartAt I.tangent ξ (Φ s τ)) (Z τ) A s₀) ∧
      (∀ᶠ τ in 𝓝[Icc a b] t, HasDerivWithinAt (fun u ↦ (Z u 1).1) (Z τ 1).2 (Icc a b) τ) ∧
      let y := fun u ↦ (Z u 1).1
      let w := fun u ↦ (Z u 1).2
      let q := fun u ↦ w u + Γ (X u) (T u) (y u)
      HasDerivWithinAt q
        (-Γ (X t) (T t) (q t) - riemannInChartLM g (X t) (T t) (T t) (y t))
        (Icc a b) t := by
  let ξ := Φ s₀ t
  let ψ := extChartAt I.tangent ξ
  let X (τ : ℝ) := (ψ (Φ s₀ τ)).1
  let T (τ : ℝ) := (ψ (Φ s₀ τ)).2
  obtain ⟨Z, hZ, hFirst, hw⟩ :=
    hawking_penrose_geodesic_variation_linearized_chart_system hcov hs₀ ht hΦ hd hΓ
  have hDeriv : HasDerivWithinAt (ψ ∘ Φ s₀)
      (VectorField.writtenInExtChartAt I.tangent ξ cov.geodesicSpray (ψ ξ))
      (Icc a b) t :=
    (hΦ.self_of_nhdsWithin hs₀).hasDerivWithinAt_extChartAt ht (mem_extChartAt_source ξ)
  have hz := mem_extChartAt_target (I := I.tangent) ξ
  have hxD : HasDerivWithinAt X (T t) (Icc a b) t := by
    have h := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t hDeriv
    change HasDerivWithinAt X
      (VectorField.writtenInExtChartAt I.tangent ξ cov.geodesicSpray (extChartAt I.tangent ξ ξ)).1
      (Icc a b) t at h
    rw [cov.fst_writtenInExtChartAt_geodesicSpray ξ hz] at h
    exact h
  have hTD : HasDerivWithinAt T
      (-christoffel (metricInChart I ξ.proj) (X t) (T t) (T t)) (Icc a b) t := by
    have h := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t hDeriv
    change HasDerivWithinAt T
      (VectorField.writtenInExtChartAt I.tangent ξ cov.geodesicSpray (extChartAt I.tangent ξ ξ)).2
      (Icc a b) t at h
    rw [hawking_penrose_snd_geodesicSpray_in_chart hcov ξ hz] at h
    exact h
  have hBase : X t = extChartAt I ξ.proj ξ.proj :=
    congrArg Prod.fst (extChartAt_totalSpace_apply (IB := I) (p := ξ) (x := ξ) (mem_chart_source H _))
  have hSymm : ∀ᶠ z in 𝓝 (X t), ∀ u v,
      metricInChart I ξ.proj z u v = metricInChart I ξ.proj z v u := by
    rw [hBase]
    filter_upwards [(BoundarylessManifold.isOpen_extChartAt_target (J := I) ξ.proj).mem_nhds
      (mem_extChartAt_target ξ.proj)] with z hz u v
    rw [← (extChartAt I ξ.proj).right_inv hz]
    have hSource := (extChartAt I ξ.proj).map_target hz
    rw [extChartAt_source] at hSource
    rw [metricInChart_apply hSource, metricInChart_apply hSource, real_pseudoInner_comm]
  exact ⟨Z, hZ, hFirst, hawking_penrose_hasDerivWithinAt_coordinate_jacobi
    hSymm hΓ hxD hTD (hFirst.self_of_nhdsWithin ht) hw⟩

/-- A linear perturbation of the initial velocity through one vertex is
    an actual differentiable geodesic spray family on every fixed central
    window. Nearby rays need only exist on the window. Their transverse
    base differential is the differential of the point exponential. -/
theorem hawking_penrose_vertex_spray_variation
    {p : M} (k w : TangentSpace I p) {b : ℝ} (hb : 0 ≤ b)
    (hDomain : b ∈ cov.geodesicDomain ⟨p, k⟩) :
    let v (r : ℝ) : TangentBundle I M := ⟨p, k + r • w⟩
    let Φ (r t : ℝ) := maximalIntegralCurve cov.geodesicSpray (v r) t
    (∀ᶠ r in 𝓝 (0 : ℝ), IsMIntegralCurveOn (Φ r) cov.geodesicSpray (Icc 0 b)) ∧
    (∀ t ∈ Icc (0 : ℝ) b, MDifferentiableAt 𝓘(ℝ) I.tangent (fun r ↦ Φ r t) 0) ∧
    (∀ t ∈ Icc (0 : ℝ) b,
      (⟨(Φ 0 t).proj, mfderiv 𝓘(ℝ) I (fun r ↦ (Φ r t).proj) 0 (1 : ℝ)⟩ : TangentBundle I M) =
        ⟨cov.expAt p (t • k), mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.expAt p u) (t • k) (t • w)⟩) := by
  letI : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  letI : IsManifold I.tangent ((1 : ℕ∞) : ℕ∞ω) (TangentBundle I M) := by
    have : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 1) M := IsManifold.of_le (n := 3) (by norm_num)
    have : IsManifold I ((1 : ℕ∞) : ℕ∞ω) M := IsManifold.of_le (n := 3) (by norm_num)
    have : ContMDiffVectorBundle ((1 : ℕ∞) : ℕ∞ω) E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    infer_instance
  let kE : E := k
  let wE : E := w
  let v (r : ℝ) : TangentBundle I M := ⟨p, k + r • w⟩
  let Φ (r t : ℝ) := maximalIntegralCurve cov.geodesicSpray (v r) t
  have hInitialData : ContDiff ℝ 1 (fun r : ℝ ↦ kE + r • wE) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hvSmooth : ContMDiffAt 𝓘(ℝ) I.tangent 1 v 0 := by
    have hInclude : ContMDiffAt 𝓘(ℝ, E) (I.prod 𝓘(ℝ, E)) 1
        (fun u : E ↦ (⟨p, u⟩ : TangentBundle I M)) (kE + (0 : ℝ) • wE) :=
      Bundle.contMDiffAt_fiberInclusion_tangentBundle (I := I) p _
    have hData : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) 1 (fun r : ℝ ↦ kE + r • wE) 0 :=
      hInitialData.contMDiff.contMDiffAt
    have hComp : ContMDiffAt 𝓘(ℝ) (I.prod 𝓘(ℝ, E)) 1
        ((fun u : E ↦ (⟨p, u⟩ : TangentBundle I M)) ∘ (fun r : ℝ ↦ kE + r • wE)) 0 :=
      hInclude.comp 0 hData
    exact hComp
  have hEnd : ∀ᶠ r in 𝓝 (0 : ℝ), b ∈ cov.geodesicDomain (v r) := by
    let g (r : ℝ) : E := b • (kE + r • wE)
    have hg : Continuous g := by dsimp [g]; fun_prop
    have hAt : g 0 ∈ cov.expDomainAt p := by
      change (⟨p, g 0⟩ : TangentBundle I M) ∈ cov.expDomain
      change (⟨p, b • (kE + (0 : ℝ) • wE)⟩ : TangentBundle I M) ∈ cov.expDomain
      rw [zero_smul, add_zero]
      exact (cov.maximalGeodesic_eq_expAt hDomain).1
    filter_upwards [((cov.isOpen_expDomainAt p).preimage hg).mem_nhds hAt] with r hr
    have ht := (cov.mem_geodesicDomain_smul (v := v r) (a := b) (u := 1)).1
      (cov.mem_expDomainAt.1 (show b • (k + r • w) ∈ cov.expDomainAt p from hr))
    simpa only [mul_one] using ht
  have hAll : ∀ᶠ r in 𝓝 (0 : ℝ), Icc 0 b ⊆ cov.geodesicDomain (v r) :=
    hEnd.mono fun r hr ↦ (cov.ordConnected_geodesicDomain (v r)).out
      (cov.zero_mem_geodesicDomain _) hr
  have hFlow : ∀ᶠ r in 𝓝 (0 : ℝ), IsMIntegralCurveOn (Φ r) cov.geodesicSpray (Icc 0 b) :=
    hAll.mono fun r hr t ht ↦
      ((isMIntegralCurveOn_maximalIntegralCurve cov.contMDiff_geodesicSpray_one (v r)) t (hr ht)).mono hr
  have hDifferentiable (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) :
      MDifferentiableAt 𝓘(ℝ) I.tangent (fun r ↦ Φ r t) 0 := by
    have hev : ∀ᶠ r in 𝓝[(univ : Set ℝ)] 0,
        t ∈ maximalIntegralCurveDomain cov.geodesicSpray (v r) :=
      nhdsWithin_le_nhds (hAll.mono fun r hr ↦ hr ht)
    have hParam := hvSmooth.contMDiffWithinAt.maximalIntegralCurve le_rfl
      cov.contMDiff_geodesicSpray_one (mem_univ (0 : ℝ)) hev
    exact (contMDiffWithinAt_univ.1 hParam).mdifferentiableAt one_ne_zero
  refine ⟨hFlow, hDifferentiable, fun t ht ↦ ?_⟩
  let g (r : ℝ) : E := t • (kE + r • wE)
  let exp (u : E) := cov.expAt p u
  have hBase : (fun r ↦ (Φ r t).proj) =ᶠ[𝓝 (0 : ℝ)] exp ∘ g :=
    hAll.mono fun r hr ↦ (cov.maximalGeodesic_eq_expAt (hr ht)).2
  have hgZero : g 0 = t • kE := by
    change t • (kE + (0 : ℝ) • wE) = t • kE
    rw [zero_smul, add_zero]
  have hExpDom : g 0 ∈ cov.expDomainAt p := by
    change (⟨p, g 0⟩ : TangentBundle I M) ∈ cov.expDomain
    exact (cov.maximalGeodesic_eq_expAt (hAll.self_of_nhds ht)).1
  have hExpDiff := ((cov.mdifferentiableOn_expAt p) (g 0) hExpDom).mdifferentiableAt
    ((cov.isOpen_expDomainAt p).mem_nhds hExpDom)
  have hg : HasDerivAt g (t • wE) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const wE).const_add kE
    change HasDerivAt (t • (fun r : ℝ ↦ kE + r • wE)) (t • wE) 0
    simpa only [id_eq, one_smul] using h.const_smul t
  have hJet : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) g 0 (1 : ℝ) = t • w := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ g 0 1 = _
    rw [fderiv_apply_one_eq_deriv, hg.deriv]
    rfl
  have hGerm : (fun r ↦ (Φ r t).proj) =ᶠ[𝓝[(univ : Set ℝ)] 0] exp ∘ g :=
    nhdsWithin_le_nhds hBase
  have hVelocity := hGerm.velocityWithin_eq_of_mem (I := I) (mem_univ (0 : ℝ))
  rw [velocityWithin_univ, velocityWithin_univ] at hVelocity
  change velocity I (fun r ↦ (Φ r t).proj) 0 = _
  refine hVelocity.trans ?_
  change (⟨exp (g 0), (velocity I (exp ∘ g) 0).2⟩ : TangentBundle I M) = _
  have hV := velocity_comp_left (φ := exp) hExpDiff hg.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  rw [hV]
  change (⟨exp (g 0), mfderiv 𝓘(ℝ, E) I exp (g 0) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) g 0 (1 : ℝ))⟩ :
    TangentBundle I M) = _
  rw [hJet, hgZero]
  rfl

/-- Read a coordinate Jacobi derivative back into the intrinsic second
    covariant derivative. The local chart must read the actual first
    covariant derivative along the curve. -/
theorem hawking_penrose_intrinsic_jacobi_of_chart_derivative
    (hcov : cov.IsPseudoLeviCivitaConnection)
    {γ : ℝ → M} {s : Set ℝ} {t : ℝ} {x₀ : M}
    (hx : γ t ∈ (chartAt H x₀).source) (hs : UniqueDiffWithinAt ℝ s t)
    (J : ∀ u, TangentSpace I (γ u))
    (hD : MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun u ↦ (⟨γ u, cov.covDerivWithin γ s J u⟩ : TangentBundle I M)) s t)
    (hCoordinate :
      let e := trivializationAt E (TangentSpace I) x₀
      let g := metricInChart I x₀
      let x := extChartAt I x₀ (γ t)
      let k := e.continuousLinearMapAt ℝ (γ t) (velocityWithin I γ s t).2
      let q := fun u ↦ e.continuousLinearMapAt ℝ (γ u) (cov.covDerivWithin γ s J u)
      HasDerivWithinAt q
        (-christoffel g x k (q t) - riemannInChartLM g x k k
          (e.continuousLinearMapAt ℝ (γ t) (J t))) s t) :
    cov.covDerivWithin γ s (cov.covDerivWithin γ s J) t =
      -cov.tidalMap (γ t) (velocityWithin I γ s t).2 (J t) := by
  let e := trivializationAt E (TangentSpace I) x₀
  have he : γ t ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using hx
  have hz := (extChartAt I x₀).map_source (by rwa [extChartAt_source])
  have hzi : extChartAt I x₀ (γ t) ∈ interior (extChartAt I x₀).target := by
    rw [(BoundarylessManifold.isOpen_extChartAt_target (J := I) x₀).interior_eq]
    exact hz
  have hRead := hcov.continuousLinearMapAt_covDerivWithin_eq_christoffel hx hzi hs hD
  have hDerivative := hCoordinate.derivWithin hs
  let T := (show TangentSpace I (γ t) from (velocityWithin I γ s t).2)
  have hTidal := hcov.continuousLinearMapAt_curvatureTensor_of_mem_interior hx hzi
    (e.continuousLinearMapAt ℝ (γ t) (J t))
    (e.continuousLinearMapAt ℝ (γ t) T)
    (e.continuousLinearMapAt ℝ (γ t) T)
  change e.continuousLinearMapAt ℝ (γ t)
    (cov.curvatureTensor (γ t)
      (e.symmL ℝ (γ t) (e.continuousLinearMapAt ℝ (γ t) (J t)))
      (e.symmL ℝ (γ t) (e.continuousLinearMapAt ℝ (γ t) T))
      (e.symmL ℝ (γ t) (e.continuousLinearMapAt ℝ (γ t) T))) = _ at hTidal
  simp only [e.symmL_continuousLinearMapAt (R := ℝ) he, ← tidalMap_apply] at hTidal
  have hLeft : Function.LeftInverse (e.symmL ℝ (γ t)) (e.continuousLinearMapAt ℝ (γ t)) :=
    fun u ↦ e.symmL_continuousLinearMapAt (R := ℝ) he u
  apply hLeft.injective
  change e.continuousLinearMapAt ℝ (γ t) (cov.covDerivWithin γ s (cov.covDerivWithin γ s J) t) =
      e.continuousLinearMapAt ℝ (γ t) (-cov.tidalMap (γ t) T (J t))
  rw [map_neg, hTidal]
  dsimp only at hRead hDerivative
  rw [hRead, hDerivative]
  abel


private theorem geodesic_variation_chart_readouts
    {Φ : ℝ → ℝ → TangentBundle I M} {A : Set ℝ} {s₀ a b t : ℝ}
    (hcov : cov.IsPseudoLeviCivitaConnection) (hs₀ : s₀ ∈ A) (hA : UniqueDiffWithinAt ℝ A s₀)
    (hab : a < b) (ht : t ∈ Icc a b)
    (hΦ : ∀ᶠ s in 𝓝[A] s₀, IsMIntegralCurveOn (Φ s) cov.geodesicSpray (Icc a b))
    (hd : ∀ τ ∈ Icc a b, MDifferentiableWithinAt 𝓘(ℝ) I.tangent (fun s ↦ Φ s τ) A s₀)
    {Z : ℝ → ℝ →L[ℝ] E × E}
    (hZ : ∀ᶠ τ in 𝓝[Icc a b] t,
      HasFDerivWithinAt (fun s ↦ extChartAt I.tangent (Φ s₀ t) (Φ s τ)) (Z τ) A s₀)
    (hFirst : ∀ᶠ τ in 𝓝[Icc a b] t,
      HasDerivWithinAt (fun u ↦ (Z u 1).1) (Z τ 1).2 (Icc a b) τ) :
    let γ := fun τ ↦ (Φ s₀ τ).proj
    let J (τ : ℝ) := mfderivWithin 𝓘(ℝ) I (fun s ↦ (Φ s τ).proj) A s₀
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s₀).symm 1)
    let e := trivializationAt E (TangentSpace I) (γ t)
    let X := fun τ ↦ (extChartAt I.tangent (Φ s₀ t) (Φ s₀ τ)).1
    let T := fun τ ↦ (extChartAt I.tangent (Φ s₀ t) (Φ s₀ τ)).2
    let Γ := christoffel (metricInChart I (γ t))
    ((fun τ ↦ e.continuousLinearMapAt ℝ (γ τ) (J τ)) =ᶠ[𝓝[Icc a b] t]
      (fun τ ↦ (Z τ 1).1)) ∧
    ((fun τ ↦ e.continuousLinearMapAt ℝ (γ τ) (cov.covDerivWithin γ (Icc a b) J τ)) =ᶠ[𝓝[Icc a b] t]
      fun τ ↦ (Z τ 1).2 + Γ (X τ) (T τ) (Z τ 1).1) := by
  let ξ := Φ s₀ t
  let γ (τ : ℝ) := (Φ s₀ τ).proj
  let J (τ : ℝ) := mfderivWithin 𝓘(ℝ) I (fun s ↦ (Φ s τ).proj) A s₀
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s₀).symm 1)
  let e := trivializationAt E (TangentSpace I) ξ.proj
  let X (τ : ℝ) := (extChartAt I.tangent ξ (Φ s₀ τ)).1
  let T (τ : ℝ) := (extChartAt I.tangent ξ (Φ s₀ τ)).2
  let Γ := christoffel (metricInChart I ξ.proj)
  have hΦ₀ := hΦ.self_of_nhdsWithin hs₀
  have hNear : ∀ᶠ τ in 𝓝[Icc a b] t, γ τ ∈ (chartAt H ξ.proj).source :=
    ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).continuousAt
      |>.comp_continuousWithinAt (hΦ₀.continuousWithinAt ht)).preimage_mem_nhdsWithin
        ((chartAt H ξ.proj).open_source.mem_nhds (mem_chart_source H _))
  have hFst (ζ : TangentBundle I M) (hζ : ζ.proj ∈ (chartAt H ξ.proj).source) :
      (extChartAt I.tangent ξ ζ).1 = extChartAt I ξ.proj ζ.proj :=
    congrArg Prod.fst (extChartAt_totalSpace_apply (IB := I) (p := ξ) (x := ζ) hζ)
  have hRead : (fun τ ↦ e.continuousLinearMapAt ℝ (γ τ) (J τ)) =ᶠ[𝓝[Icc a b] t]
      (fun τ ↦ (Z τ 1).1) := by
    filter_upwards [hZ, hNear, self_mem_nhdsWithin] with τ hZτ hτq hτ
    have hV : MDifferentiableWithinAt 𝓘(ℝ) I (fun s ↦ (Φ s τ).proj) A s₀ :=
      (Bundle.hasMFDerivAt_proj (IB := I) (Φ s₀ τ)).mdifferentiableAt.comp_mdifferentiableWithinAt
        s₀ (hd τ hτ)
    have hNear₀ : ∀ᶠ s in 𝓝[A] s₀, (Φ s τ).proj ∈ (chartAt H ξ.proj).source :=
      hV.continuousWithinAt.preimage_mem_nhdsWithin
        ((chartAt H ξ.proj).open_source.mem_nhds hτq)
    have hev : (extChartAt I ξ.proj ∘ fun s ↦ (Φ s τ).proj) =ᶠ[𝓝[A] s₀]
        fun s ↦ (extChartAt I.tangent ξ (Φ s τ)).1 := by
      filter_upwards [hNear₀] with s hs
      exact (hFst (Φ s τ) hs).symm
    have hR := Bundle.Trivialization.continuousLinearMapAt_trivializationAt_mfderivWithin
      (f := fun s ↦ (Φ s τ).proj) (y := s₀) (p := ξ.proj) (s := A) hτq
      hV hA.uniqueMDiffWithinAt ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s₀).symm 1)
    rw [mvfderivWithin_eq_fderivWithin,
      (hZτ.fst.congr_of_eventuallyEq hev (hFst (Φ s₀ τ) hτq).symm).fderivWithin hA] at hR
    exact hR
  refine ⟨hRead, ?_⟩
  have hReadNear := eventually_eventually_nhdsWithin.2 hRead
  filter_upwards [hRead, hReadNear, hFirst, hNear, self_mem_nhdsWithin] with τ hReadAt hReadNearτ hDer hτq hτ
  have hDiff := cov.mdifferentiableWithinAt_velocityWithin_variation hs₀ hA hΦ hd hτ
  have hUnique := uniqueDiffOn_Icc hab τ hτ
  have hW : velocityWithin I γ (Icc a b) τ = Φ s₀ τ :=
    (hΦ₀.velocityWithin_proj_eq hτ hUnique)
  have hVelRead : e.continuousLinearMapAt ℝ (γ τ) (velocityWithin I γ (Icc a b) τ).2 = T τ := by
    rw [hW]
    exact (e.continuousLinearMapAt_apply_of_mem (R := ℝ) (by simpa [e] using hτq) _).trans
      (extChartAt_totalSpace_apply_snd (IB := I) ξ (Φ s₀ τ)).symm
  have hBase := hFst (Φ s₀ τ) hτq
  have hTarget := (extChartAt I ξ.proj).map_source (by rwa [extChartAt_source])
  have hTargetInt : extChartAt I ξ.proj (γ τ) ∈ interior (extChartAt I ξ.proj).target := by
    rw [(BoundarylessManifold.isOpen_extChartAt_target (J := I) ξ.proj).interior_eq]
    exact hTarget
  have hCoord := hcov.continuousLinearMapAt_covDerivWithin_eq_christoffel hτq hTargetInt hUnique hDiff
  have hD := hDer.congr_of_eventuallyEq hReadNearτ hReadAt
  change e.continuousLinearMapAt ℝ (γ τ) (cov.covDerivWithin γ (Icc a b) J τ) =
    (Z τ 1).2 + Γ (X τ) (T τ) (Z τ 1).1
  have hCoord' : e.continuousLinearMapAt ℝ (γ τ) (cov.covDerivWithin γ (Icc a b) J τ) =
      derivWithin (fun u ↦ e.continuousLinearMapAt ℝ (γ u) (J u)) (Icc a b) τ +
        Γ (extChartAt I ξ.proj (γ τ))
          (e.continuousLinearMapAt ℝ (γ τ) (velocityWithin I γ (Icc a b) τ).2)
          (e.continuousLinearMapAt ℝ (γ τ) (J τ)) := hCoord
  rw [hCoord', hD.derivWithin hUnique, hVelRead, hReadAt, ← hBase]

private theorem differentiableAt_christoffel_chart_center
    (hcov : cov.IsPseudoLeviCivitaConnection) (x₀ : M) :
    DifferentiableAt ℝ (christoffel (metricInChart I x₀)) (extChartAt I x₀ x₀) := by
  let e := trivializationAt E (TangentSpace I) x₀
  have hz := mem_extChartAt_target (I := I) x₀
  have hInv := (extChartAt I x₀).left_inv (mem_extChartAt_source (I := I) x₀)
  have hBase : (extChartAt I x₀).symm ⁻¹' e.baseSet ∈ 𝓝 (extChartAt I x₀ x₀) :=
    (continuousAt_extChartAt_symm (I := I) x₀).preimage_mem_nhds
      (e.open_baseSet.mem_nhds (by rw [hInv]; exact mem_baseSet_trivializationAt _ _ _))
  have hDomain := inter_mem
    ((BoundarylessManifold.isOpen_extChartAt_target (J := I) x₀).mem_nhds hz) hBase
  letI : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := 3) (by norm_num)
  letI : ContMDiffVectorBundle ((1 : ℕ∞ω) + 1) E (TangentSpace I : M → Type _) I :=
    ContMDiffVectorBundle.of_le (n := 2) (by norm_num)
  have hCoeff := (cov.contDiffOn_connectionCoeff (n := 1) (by norm_num) x₀).contDiffAt hDomain
  have hOpen := BoundarylessManifold.isOpen_extChartAt_target (J := I) x₀
  apply (hCoeff.differentiableAt one_ne_zero).congr_of_eventuallyEq
  filter_upwards [hOpen.mem_nhds hz] with z hz'
  exact (hcov.connectionCoeff_eq_christoffel_of_mem_interior
    (by rwa [hOpen.interior_eq])).symm

/-- An actual geodesic spray variation has an intrinsic Jacobi field. Its
    first covariant derivative is differentiable in the affine parameter
    and its second is minus the tidal acceleration. This uses only the
    first-order variational equation of the `C¹` spray. -/
theorem hawking_penrose_intrinsic_jacobi_of_geodesic_variation
    {Φ : ℝ → ℝ → TangentBundle I M} {A : Set ℝ} {s₀ a b : ℝ}
    (hcov : cov.IsPseudoLeviCivitaConnection) (hs₀ : s₀ ∈ A) (hA : UniqueDiffWithinAt ℝ A s₀)
    (hab : a < b)
    (hΦ : ∀ᶠ s in 𝓝[A] s₀, IsMIntegralCurveOn (Φ s) cov.geodesicSpray (Icc a b))
    (hd : ∀ τ ∈ Icc a b, MDifferentiableWithinAt 𝓘(ℝ) I.tangent (fun s ↦ Φ s τ) A s₀) :
    let γ := fun τ ↦ (Φ s₀ τ).proj
    let J (τ : ℝ) := mfderivWithin 𝓘(ℝ) I (fun s ↦ (Φ s τ).proj) A s₀
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s₀).symm 1)
    ∀ t ∈ Icc a b,
      MDifferentiableWithinAt 𝓘(ℝ) I.tangent
        (fun u ↦ (⟨γ u, cov.covDerivWithin γ (Icc a b) J u⟩ : TangentBundle I M)) (Icc a b) t ∧
      cov.covDerivWithin γ (Icc a b) (cov.covDerivWithin γ (Icc a b) J) t =
        -cov.tidalMap (γ t) (velocityWithin I γ (Icc a b) t).2 (J t) := by
  intro γ J t ht
  let ξ := Φ s₀ t
  let e := trivializationAt E (TangentSpace I) (γ t)
  have hCut := (extChartAt_totalSpace_apply (IB := I) (p := ξ) (x := ξ)
    (mem_chart_source H ξ.proj))
  have hX : (extChartAt I.tangent ξ ξ).1 = extChartAt I (γ t) (γ t) := congrArg Prod.fst hCut
  have hΓ : DifferentiableAt ℝ (christoffel (metricInChart I (γ t))) (extChartAt I.tangent ξ ξ).1 := by
    rw [hX]
    exact differentiableAt_christoffel_chart_center hcov (γ t)
  obtain ⟨Z, hZ, hFirst, hSecond⟩ :=
    hawking_penrose_geodesic_variation_coordinate_jacobi hcov hs₀ ht hΦ hd hΓ
  obtain ⟨hReadJ, hReadD⟩ := geodesic_variation_chart_readouts hcov hs₀ hA hab ht hΦ hd hZ hFirst
  have hReadJt := hReadJ.self_of_nhdsWithin ht
  have hReadDt := hReadD.self_of_nhdsWithin ht
  have hΦ₀ := hΦ.self_of_nhdsWithin hs₀
  have hUnique := uniqueDiffOn_Icc hab t ht
  have hVel : velocityWithin I γ (Icc a b) t = ξ := hΦ₀.velocityWithin_proj_eq ht hUnique
  have hT : (extChartAt I.tangent ξ ξ).2 =
      e.continuousLinearMapAt ℝ (γ t) (velocityWithin I γ (Icc a b) t).2 := by
    rw [hVel]
    exact (congrArg Prod.snd hCut).trans
      (e.continuousLinearMapAt_apply_of_mem (R := ℝ) (mem_baseSet_trivializationAt _ _ _) ξ.2).symm
  have hSecondRead := hSecond.congr_of_eventuallyEq hReadD hReadDt
  change HasDerivWithinAt (fun u ↦ e.continuousLinearMapAt ℝ (γ u)
      (cov.covDerivWithin γ (Icc a b) J u))
    (-christoffel (metricInChart I (γ t)) (extChartAt I.tangent ξ ξ).1
      (extChartAt I.tangent ξ ξ).2 ((Z t 1).2 +
        christoffel (metricInChart I (γ t)) (extChartAt I.tangent ξ ξ).1
          (extChartAt I.tangent ξ ξ).2 (Z t 1).1) -
      riemannInChartLM (metricInChart I (γ t)) (extChartAt I.tangent ξ ξ).1
        (extChartAt I.tangent ξ ξ).2 (extChartAt I.tangent ξ ξ).2 (Z t 1).1)
    (Icc a b) t at hSecondRead
  change e.continuousLinearMapAt ℝ (γ t) (J t) = (Z t 1).1 at hReadJt
  dsimp only at hReadDt
  rw [← hReadDt, ← hReadJt, hX, hT] at hSecondRead
  have hD : MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun u ↦ (⟨γ u, cov.covDerivWithin γ (Icc a b) J u⟩ : TangentBundle I M)) (Icc a b) t :=
    (Bundle.Trivialization.mdifferentiableWithinAt_totalSpace_iff_trivializationAt).2
      ⟨(hΦ₀.hasMFDerivWithinAt_proj ht).mdifferentiableWithinAt,
        mdifferentiableWithinAt_iff_differentiableWithinAt.2 hSecondRead.differentiableWithinAt⟩
  exact ⟨hD, hawking_penrose_intrinsic_jacobi_of_chart_derivative hcov
    (mem_chart_source H (γ t)) hUnique J hD hSecondRead⟩

/-- Differentiate the actual exponential in an angular direction. Along the
    radial geodesic this is a transverse intrinsic Jacobi field, with zero
    vertex value and the angular variation vector as its initial derivative. -/
theorem hawking_penrose_vertex_intrinsic_jacobi
    (hcov : cov.IsPseudoLeviCivitaConnection)
    {p : M} (k w : TangentSpace I p) (hAngular : pseudoInner ℝ k w = 0)
    {b : ℝ} (hb : 0 < b) (hDomain : b ∈ cov.geodesicDomain ⟨p, k⟩) :
    let Φ (r t : ℝ) := maximalIntegralCurve cov.geodesicSpray
      (⟨p, k + r • w⟩ : TangentBundle I M) t
    let γ (t : ℝ) := (Φ 0 t).proj
    let J (t : ℝ) := mfderiv 𝓘(ℝ) I (fun r ↦ (Φ r t).proj) 0 (1 : ℝ)
    (⟨γ 0, J 0⟩ : TangentBundle I M) = ⟨p, 0⟩ ∧
    (⟨γ 0, cov.covDerivWithin γ (Icc 0 b) J 0⟩ : TangentBundle I M) = ⟨p, w⟩ ∧
    ∀ t ∈ Icc (0 : ℝ) b,
      MDifferentiableWithinAt 𝓘(ℝ) I.tangent
        (fun u ↦ (⟨γ u, J u⟩ : TangentBundle I M)) (Icc 0 b) t ∧
      MDifferentiableWithinAt 𝓘(ℝ) I.tangent
        (fun u ↦ (⟨γ u, cov.covDerivWithin γ (Icc 0 b) J u⟩ : TangentBundle I M)) (Icc 0 b) t ∧
      cov.covDerivWithin γ (Icc 0 b) (cov.covDerivWithin γ (Icc 0 b) J) t =
        -cov.tidalMap (γ t) (velocityWithin I γ (Icc 0 b) t).2 (J t) ∧
      pseudoInner ℝ (velocityWithin I γ (Icc 0 b) t).2 (J t) = 0 := by
  intro Φ γ J
  let kE : E := k
  let wE : E := w
  have hOne : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1 = (1 : ℝ) := rfl
  obtain ⟨hFam, hDiff, hExp⟩ := hawking_penrose_vertex_spray_variation k w hb.le hDomain
  have hΦ : ∀ᶠ r in 𝓝[(univ : Set ℝ)] (0 : ℝ),
      IsMIntegralCurveOn (Φ r) cov.geodesicSpray (Icc 0 b) :=
    nhdsWithin_le_nhds hFam
  have hDiffWithin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) :
      MDifferentiableWithinAt 𝓘(ℝ) I.tangent (fun r ↦ Φ r t) univ 0 :=
    (hDiff t ht).mdifferentiableWithinAt
  have hZero : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  have hU : UniqueDiffWithinAt ℝ (univ : Set ℝ) (0 : ℝ) := uniqueDiffWithinAt_univ
  have hRow (r : ℝ) : Φ r 0 = (⟨p, k + r • w⟩ : TangentBundle I M) :=
    maximalIntegralCurve_zero _ _
  have hInitial : (⟨γ 0, J 0⟩ : TangentBundle I M) = ⟨p, 0⟩ := by
    change (⟨(Φ 0 0).proj, mfderiv 𝓘(ℝ) I (fun r ↦ (Φ r 0).proj) 0 (1 : ℝ)⟩ :
      TangentBundle I M) = _
    have hc : (fun r ↦ (Φ r 0).proj) = (fun _ : ℝ ↦ p) :=
      funext (fun r ↦ congrArg TotalSpace.proj (hRow r))
    have hBase0 : (Φ 0 0).proj = p := congrFun hc 0
    rw [hc, mfderiv_const]
    change (⟨(Φ 0 0).proj, (0 : E)⟩ : TangentBundle I M) = ⟨p, 0⟩
    exact congrArg (fun x : M ↦ (⟨x, 0⟩ : TangentBundle I M)) hBase0
  have hSwap := cov.covDerivWithin_variation_eq hcov.torsion (mem_univ (0 : ℝ))
    hU hΦ hDiffWithin hb hZero
  have hVertexDerivative : cov.covDerivWithin (fun _ : ℝ ↦ p) univ (fun r ↦ k + r • w) 0 = w := by
    have hLinear : HasDerivAt (fun r : ℝ ↦ kE + r • wE) wE 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const wE).const_add kE
    rw [covDerivWithin_def, pullbackWithin_eq_localConnectionForm, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, mfderivWithin_const,
      zero_apply, map_zero, add_zero, TangentBundle.continuousLinearMapAt_trivializationAt_self,
      TangentBundle.symmL_trivializationAt_self, mvfderivWithin_eq_fderivWithin]
    exact hLinear.hasDerivWithinAt.derivWithin hU
  have hSlope : (⟨γ 0, cov.covDerivWithin γ (Icc 0 b) J 0⟩ : TangentBundle I M) = ⟨p, w⟩ := by
    have hEq : cov.covDerivWithin γ (Icc 0 b) J 0 =
        cov.covDerivWithin (fun r ↦ (Φ r 0).proj) univ (fun r ↦ (Φ r 0).2) 0 := by
      simpa only [γ, J, hOne, mfderivWithin_univ] using hSwap
    rw [hEq]
    let slope (f : ℝ → TangentBundle I M) : TangentBundle I M :=
      ⟨(f 0).proj, cov.covDerivWithin (fun r ↦ (f r).proj) univ (fun r ↦ (f r).2) 0⟩
    change slope (fun r ↦ Φ r 0) = _
    rw [funext hRow]
    exact congrArg (TotalSpace.mk' E p) hVertexDerivative
  have hJacobi := hawking_penrose_intrinsic_jacobi_of_geodesic_variation hcov
    (mem_univ (0 : ℝ)) hU hb hΦ hDiffWithin
  refine ⟨hInitial, hSlope, fun t ht ↦ ?_⟩
  have hJ := cov.mdifferentiableWithinAt_velocityWithin_variation (mem_univ (0 : ℝ))
    hU hΦ hDiffWithin ht
  have hJ' : MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun u ↦ (⟨γ u, J u⟩ : TangentBundle I M)) (Icc 0 b) t := by
    simpa only [γ, J, velocityWithin, hOne, mfderivWithin_univ] using hJ
  obtain ⟨hDJ, hEquation⟩ := hJacobi t ht
  refine ⟨hJ', ?_, ?_, ?_⟩
  · simpa only [γ, J, hOne, mfderivWithin_univ] using hDJ
  · simpa only [γ, J, hOne, mfderivWithin_univ] using hEquation
  · have hVel : velocityWithin I γ (Icc 0 b) t =
        (⟨γ t, (velocityWithin I γ (Icc 0 b) t).2⟩ : TangentBundle I M) := rfl
    rcases ht.1.eq_or_lt with htZero | htPos
    · subst t
      have hBase := congrArg TotalSpace.proj hInitial
      have hJZero := hInitial.trans (congrArg
        (fun x : M ↦ (⟨x, 0⟩ : TangentBundle I M)) hBase.symm)
      rw [TotalSpace.mk_inj.mp hJZero]
      exact pseudoInner_zero_right _
    · let exp (v : E) := cov.expAt p v
      let radial (u : ℝ) : E := u • kE
      have hMainDomain : Icc (0 : ℝ) b ⊆ cov.geodesicDomain ⟨p, k⟩ :=
        (cov.ordConnected_geodesicDomain _).out (cov.zero_mem_geodesicDomain _) hDomain
      have hBase (u : ℝ) (hu : u ∈ Icc (0 : ℝ) b) : γ u = exp (radial u) := by
        have hZeroK : k + (0 : ℝ) • w = k := by rw [zero_smul, add_zero]
        change (maximalIntegralCurve cov.geodesicSpray (⟨p, k + (0 : ℝ) • w⟩ :
          TangentBundle I M) u).proj = exp (radial u)
        rw [hZeroK]
        exact (cov.maximalGeodesic_eq_expAt (hMainDomain hu)).2
      have hIn : radial t ∈ cov.expDomainAt p :=
        (cov.maximalGeodesic_eq_expAt (hMainDomain ht)).1
      have hOpen := (cov.isOpen_expDomainAt p).mem_nhds hIn
      have hExpDiff := ((cov.mdifferentiableOn_expAt p) (radial t) hIn).mdifferentiableAt hOpen
      have hRad : HasDerivAt radial kE t := by
        simpa only [radial, id_eq, one_smul] using (hasDerivAt_id t).smul_const kE
      have hUnique := uniqueDiffOn_Icc hb t ht
      have hRadVel : (velocityWithin 𝓘(ℝ, E) radial (Icc 0 b) t).2 = k := by
        change mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) radial (Icc 0 b) t (1 : ℝ) = _
        rw [mfderivWithin_eq_fderivWithin]
        exact hRad.hasDerivWithinAt.derivWithin hUnique
      have hV : velocityWithin I γ (Icc 0 b) t =
          (⟨exp (radial t), mfderiv 𝓘(ℝ, E) I exp (radial t) k⟩ : TangentBundle I M) := by
        rw [velocityWithin_congr_of_mem (I := I) hBase ht]
        change (⟨exp (radial t), (velocityWithin I (exp ∘ radial) (Icc 0 b) t).2⟩ :
          TangentBundle I M) = _
        have h := velocityWithin_comp_left (φ := exp) hExpDiff
          hRad.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.mdifferentiableWithinAt hUnique
        rw [h, hRadVel]
      have hGauss := hcov.inner_mfderiv_expAt_radial
        (show radial t ∈ interior (cov.expDomainAt p) by rwa [(cov.isOpen_expDomainAt p).interior_eq])
        (t • w)
      change pseudoInner ℝ (mfderiv 𝓘(ℝ, E) I exp (radial t) (t • k))
        (mfderiv 𝓘(ℝ, E) I exp (radial t) (t • w)) = pseudoInner ℝ (t • k) (t • w) at hGauss
      have hSmul : mfderiv 𝓘(ℝ, E) I exp (radial t) (t • k) =
          t • mfderiv 𝓘(ℝ, E) I exp (radial t) k := map_smul _ _ _
      rw [hSmul, real_pseudoInner_smul_left, real_pseudoInner_smul_left,
        pseudoInner_smul_right, hAngular, mul_zero, mul_zero] at hGauss
      exact (pseudoInner_eq_of_tangentBundle_eq (hVel.symm.trans hV) (hExp t ht)).trans
        ((mul_eq_zero.mp hGauss).resolve_left htPos.ne')

end SprayInChart

end Coelestis.GeneralRelativity
