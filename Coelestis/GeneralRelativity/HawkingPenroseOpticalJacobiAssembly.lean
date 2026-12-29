import Coelestis.GeneralRelativity.HawkingPenroseJacobiParent
import Coelestis.GeneralRelativity.HawkingPenrosePointOpticalDataAssembly

/-!
# GR-14 · Regular optical cuts and the vertex Jacobi expansion

On a screen with the positive metric `-g`, the projected negative-orthonormal
cut basis gives an orthogonal matrix. If its value and covariant slope
are related to the vertex Jacobi matrices by the same change of angular
basis, the cut expansion equals the normalized Jacobi trace at that
parameter. The matrix calculation includes the rank-zero case.

The actual cut slope is transported by exchanging the two covariant
derivatives of the angular geodesic variation. The null generator part is
removed using the affine dilation of the same geodesic. A separate
point-alternative theorem preserves rays that already have a chronological
exit and transfers the remaining regular optical rays at their original cut.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold Bundle Module Matrix
open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped ContDiff Manifold Topology

namespace Coelestis.GeneralRelativity

section Screen

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [PseudoInnerProductSpace ℝ V] {d : ℕ} {k : V}

/-- Pairing two transverse vectors equals the negative dot product of their
    coordinates in an orthonormal frame of the null screen. -/
theorem hawking_penrose_inner_eq_neg_sum_screen_coordinates
    (F : Fin d → V) (hDimension : d = finrank ℝ (NullScreen k))
    (hOrthogonal : ∀ i, pseudoInner ℝ k (F i) = 0)
    (hGram : ∀ i j, pseudoInner ℝ (F i) (F j) = if i = j then -1 else 0)
    (x y : V) (hx : pseudoInner ℝ k x = 0) (hy : pseudoInner ℝ k y = 0) :
    pseudoInner ℝ x y = -(∑ i, (-pseudoInner ℝ x (F i)) * (-pseudoInner ℝ y (F i))) := by
  classical
  let q (v : V) (hv : pseudoInner ℝ k v = 0) : NullScreen k :=
    (screenLine k).mkQ ⟨v, mem_orthogonal_span_singleton.2 hv⟩
  let B (i : Fin d) : NullScreen k := q (F i) (hOrthogonal i)
  have hB (i j : Fin d) : screenMetric k (B i) (B j) = if i = j then -1 else 0 :=
    hGram i j
  have hInd : LinearIndependent ℝ B :=
    LinearMap.BilinForm.linearIndependent_of_iIsOrtho (B := screenMetric k)
      (fun i j hij ↦ (hB i j).trans (if_neg hij))
      (fun i ↦ by rw [hB, if_pos rfl]; norm_num)
  let e := basisOfLinearIndependentOfCardEqFinrank' B hInd
    (by simpa only [Fintype.card_fin] using hDimension)
  have he (i : Fin d) : e i = B i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' B hInd _) i
  have hCoordinate (v : V) (hv : pseudoInner ℝ k v = 0) (i : Fin d) :
      e.repr (q v hv) i = -pseudoInner ℝ v (F i) := by
    let L := (screenMetric k).flip (B i)
    have hVal : L (q v hv) = pseudoInner ℝ v (F i) := rfl
    have hSum : L (q v hv) = -(e.repr (q v hv) i) := by
      conv_lhs => rw [← e.sum_repr (q v hv), map_sum]
      simp only [map_smul, he, L, smul_eq_mul]
      change (∑ j, e.repr (q v hv) j * screenMetric k (B j) (B i)) = _
      simp only [hB]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hi
        exact (hi (Finset.mem_univ _)).elim
    linarith
  have hExpand : screenMetric k (q x hx) (q y hy) =
      ∑ i, e.repr (q x hx) i * screenMetric k (B i) (q y hy) := by
    let L := (screenMetric k).flip (q y hy)
    change L (q x hx) = _
    conv_lhs => rw [← e.sum_repr (q x hx), map_sum]
    simp only [map_smul, he, smul_eq_mul]
    rfl
  change screenMetric k (q x hx) (q y hy) = _
  rw [hExpand, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hCoordinate x hx i]
  change (-pseudoInner ℝ x (F i)) * pseudoInner ℝ (F i) y =
    -((-pseudoInner ℝ x (F i)) * (-pseudoInner ℝ y (F i)))
  rw [real_pseudoInner_comm (F i) y]
  ring

/-- A transverse vector is the sum of its screen coordinates plus a
    multiple of the null generator, with no choice of a second null vector. -/
theorem hawking_penrose_screen_vector_eq_coordinates_add_generator
    (F : Fin d → V) (hDimension : d = finrank ℝ (NullScreen k))
    (hOrthogonal : ∀ i, pseudoInner ℝ k (F i) = 0)
    (hGram : ∀ i j, pseudoInner ℝ (F i) (F j) = if i = j then -1 else 0)
    (x : V) (hx : pseudoInner ℝ k x = 0) :
    ∃ r : ℝ, x = (∑ i, (-pseudoInner ℝ x (F i)) • F i) + r • k := by
  classical
  let xPerp : orthogonalHyperplane k := ⟨x, mem_orthogonal_span_singleton.2 hx⟩
  let FPerp (i : Fin d) : orthogonalHyperplane k := ⟨F i, mem_orthogonal_span_singleton.2 (hOrthogonal i)⟩
  let c (i : Fin d) := -pseudoInner ℝ x (F i)
  let q := (screenLine k).mkQ
  let B (i : Fin d) := q (FPerp i)
  let Q := q xPerp
  have hB (i j : Fin d) : screenMetric k (B i) (B j) = if i = j then -1 else 0 :=
    hGram i j
  have hInd : LinearIndependent ℝ B :=
    LinearMap.BilinForm.linearIndependent_of_iIsOrtho (B := screenMetric k)
      (fun i j hij ↦ (hB i j).trans (if_neg hij))
      (fun i ↦ by rw [hB, if_pos rfl]; norm_num)
  let e := basisOfLinearIndependentOfCardEqFinrank' B hInd
    (by simpa only [Fintype.card_fin] using hDimension)
  have he (i : Fin d) : e i = B i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' B hInd _) i
  have hCoordinate (i : Fin d) : e.repr Q i = c i := by
    let L := (screenMetric k).flip (B i)
    have hVal : L Q = pseudoInner ℝ x (F i) := rfl
    have hSum : L Q = -(e.repr Q i) := by
      conv_lhs => rw [← e.sum_repr Q, map_sum]
      simp only [map_smul, he, L, smul_eq_mul]
      change (∑ j, e.repr Q j * screenMetric k (B j) (B i)) = _
      simp only [hB]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hi
        exact (hi (Finset.mem_univ _)).elim
    change e.repr Q i = -pseudoInner ℝ x (F i)
    linarith
  let S : orthogonalHyperplane k := ∑ i, c i • FPerp i
  have hQ : q S = Q := by
    simp only [S, map_sum, map_smul]
    change (∑ i, c i • B i) = Q
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [hCoordinate i, he i] :
      (∑ i, e.repr Q i • e i) = ∑ i, c i • B i).symm.trans (e.sum_repr Q)
  have hKer : xPerp - S ∈ LinearMap.ker q := by
    rw [LinearMap.mem_ker, map_sub, hQ]
    exact sub_self Q
  have hLine : xPerp - S ∈ screenLine k := by
    change xPerp - S ∈ LinearMap.ker (screenLine k).mkQ at hKer
    rwa [Submodule.ker_mkQ] at hKer
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_comap.mp hLine)
  have hSum : (S : V) = ∑ i, c i • F i := by
    change (orthogonalHyperplane k).subtype (∑ i, c i • FPerp i) = _
    simp only [map_sum, map_smul]
    rfl
  change r • k = x - (S : V) at hr
  refine ⟨r, ?_⟩
  rw [← hSum, hr]
  abel

/-- Optical value and slope columns related to the vertex Jacobi columns by
    the same angular change of basis give exactly the cut expansion at the
    cut parameter. The two coordinate identifications are explicit inputs. -/
theorem hawking_penrose_cut_trace_eq_vertex_jacobi_trace_of_coordinates
    (F : Fin d → V) (hDimension : d = finrank ℝ (NullScreen k))
    (hOrthogonal : ∀ i, pseudoInner ℝ k (F i) = 0)
    (hGram : ∀ i j, pseudoInner ℝ (F i) (F j) = if i = j then -1 else 0)
    (X Y : Fin d → V)
    (hX : ∀ i, pseudoInner ℝ k (X i) = 0) (hY : ∀ i, pseudoInner ℝ k (Y i) = 0)
    (hCutGram : ∀ i j, pseudoInner ℝ (X i) (X j) = if i = j then -1 else 0)
    (A U C : Matrix (Fin d) (Fin d) ℝ)
    (hValue : ∀ i j, -pseudoInner ℝ (X j) (F i) = (A * C) i j)
    (hSlope : ∀ i j, -pseudoInner ℝ (Y j) (F i) = (U * C) i j) :
    ∃ R : Matrix (Fin d) (Fin d) ℝ, A * R = 1 ∧
      trace (U * R) = -∑ i, pseudoInner ℝ (Y i) (X i) := by
  classical
  let B := A * C
  have hOrthB : Bᵀ * B = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    change (∑ l, (A * C) l i * (A * C) l j) = _
    simp_rw [← hValue]
    have hPair := hawking_penrose_inner_eq_neg_sum_screen_coordinates F hDimension hOrthogonal
      hGram (X i) (X j) (hX i) (hX j)
    rw [hCutGram] at hPair
    by_cases hij : i = j
    · simpa [Matrix.one_apply, hij] using congrArg Neg.neg hPair.symm
    · simpa [Matrix.one_apply, hij] using congrArg Neg.neg hPair.symm
  have hBInv : B * Bᵀ = 1 := mul_eq_one_comm.mp hOrthB
  refine ⟨C * Bᵀ, by rw [← mul_assoc]; exact hBInv, ?_⟩
  rw [← mul_assoc, Matrix.trace_mul_comm, Matrix.trace, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (Bᵀ * (U * C)) i i = _
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  change (∑ l, (A * C) l i * (U * C) l i) = -pseudoInner ℝ (Y i) (X i)
  have hPair := hawking_penrose_inner_eq_neg_sum_screen_coordinates F hDimension hOrthogonal
    hGram (Y i) (X i) (hY i) (hX i)
  simp_rw [← hSlope, ← hValue]
  rw [hPair, neg_neg]
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

end Screen

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 3 M] [BoundarylessManifold I M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [BoundarylessManifold J N]

local notation "Dg" => pseudoLeviCivitaConnection I M

/-- At any parameter in the domain, the actual tangent-bundle spray has the
    base point and radial tangent supplied by the exponential differential. -/
theorem hawking_penrose_vertex_spray_eq_exponential_radial_at
    {p : M} (k : TangentSpace I p) {a : ℝ}
    (hDomain : a ∈ (Dg).geodesicDomain ⟨p, k⟩) :
    maximalIntegralCurve (Dg).geodesicSpray (⟨p, k⟩ : TangentBundle I M) a =
      ⟨(Dg).expAt p (a • k),
        mfderiv 𝓘(ℝ, E) I (fun u : E ↦ (Dg).expAt p u) (a • k) k⟩ := by
  letI : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  let v : TangentBundle I M := ⟨p, k⟩
  let γ := (Dg).maximalGeodesic v
  let kE : E := k
  let f (u : E) := (Dg).expAt p u
  let g (t : ℝ) : E := t • kE
  have hNear : ∀ᶠ t in 𝓝 a, t ∈ (Dg).geodesicDomain v :=
    ((Dg).isOpen_geodesicDomain v).mem_nhds hDomain
  have hEq : γ =ᶠ[𝓝 a] f ∘ g := hNear.mono fun t ht ↦ ((Dg).maximalGeodesic_eq_expAt ht).2
  have hEqWithin : γ =ᶠ[𝓝[(univ : Set ℝ)] a] f ∘ g := nhdsWithin_le_nhds hEq
  have hVelEq := Filter.EventuallyEq.velocityWithin_eq_of_mem (I := I) hEqWithin (mem_univ a)
  rw [velocityWithin_univ, velocityWithin_univ] at hVelEq
  have hIs := isMIntegralCurveOn_maximalIntegralCurve (Dg).contMDiff_geodesicSpray_one v
  have hVel : velocity I γ a = maximalIntegralCurve (Dg).geodesicSpray v a := by
    rw [← velocityWithin_of_mem_nhds hNear]
    exact hIs.velocityWithin_proj_eq hDomain (uniqueDiffWithinAt_of_mem_nhds hNear)
  have hIn : g a ∈ (Dg).expDomainAt p := ((Dg).maximalGeodesic_eq_expAt hDomain).1
  have hf := (((Dg).mdifferentiableOn_expAt p) (g a) hIn).mdifferentiableAt
    (((Dg).isOpen_expDomainAt p).mem_nhds hIn)
  have hg : HasDerivAt g kE a := by
    simpa only [g, id_eq, one_smul] using (hasDerivAt_id a).smul_const kE
  have hEval : (velocity 𝓘(ℝ, E) g a).2 = kE := by
    change mfderiv 𝓘(ℝ) 𝓘(ℝ, E) g a (1 : ℝ) = kE
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ g a 1 = kE
    rw [fderiv_apply_one_eq_deriv, hg.deriv]
  refine hVel.symm.trans (hVelEq.trans ?_)
  change (⟨f (g a), (velocity I (f ∘ g) a).2⟩ : TangentBundle I M) = _
  have hc := velocity_comp_left (φ := f) hf hg.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  change (velocity I (f ∘ g) a).2 =
    mfderiv 𝓘(ℝ, E) I f (g a) (velocity 𝓘(ℝ, E) g a).2 at hc
  rw [hEval] at hc
  exact congrArg (TotalSpace.mk' E (f (g a))) hc

/-- The covariant derivative of a tangent-bundle path's fibre component is
    determined by its point and manifold derivative at the same parameter. -/
theorem hawking_penrose_covDerivWithin_eq_of_tangent_path_derivative
    {β₁ β₂ : ℝ → TangentBundle I M}
    (hβ₁ : MDifferentiableAt 𝓘(ℝ) I.tangent β₁ 0)
    (hβ₂ : MDifferentiableAt 𝓘(ℝ) I.tangent β₂ 0)
    (hPoint : β₁ 0 = β₂ 0)
    (hDeriv : mfderiv 𝓘(ℝ) I.tangent β₁ 0 = mfderiv 𝓘(ℝ) I.tangent β₂ 0) :
    (⟨(β₁ 0).proj, (Dg).covDerivWithin (fun r ↦ (β₁ r).proj) univ (fun r ↦ (β₁ r).2) 0⟩ :
      TangentBundle I M) =
      ⟨(β₂ 0).proj, (Dg).covDerivWithin (fun r ↦ (β₂ r).proj) univ (fun r ↦ (β₂ r).2) 0⟩ := by
  let base (v : TangentBundle I M) := v.proj
  let ξ (v : TangentBundle I M) : TangentSpace I (base v) := v.2
  let lift (v : TangentBundle I M) (A : ℝ →L[ℝ] E × E) : TangentBundle I M :=
    ⟨base v, (Dg).pullbackWithin I.tangent base univ ξ v (A 1)⟩
  have hIdentity (v : TangentBundle I M) :
      MDifferentiableWithinAt I.tangent I.tangent (fun w ↦
        (⟨base w, ξ w⟩ : TangentBundle I M)) univ v := by
    have hEq : (fun w : TangentBundle I M ↦ ⟨base w, ξ w⟩) = id := funext TotalSpace.eta
    rw [hEq]
    exact mdifferentiableWithinAt_id
  have hFormula (β : ℝ → TangentBundle I M) (hβ : MDifferentiableAt 𝓘(ℝ) I.tangent β 0) :
      (⟨(β 0).proj, (Dg).covDerivWithin (fun r ↦ (β r).proj) univ (fun r ↦ (β r).2) 0⟩ :
        TangentBundle I M) = lift (β 0) (mfderiv 𝓘(ℝ) I.tangent β 0) := by
    have he := (Dg).pullbackWithin_comp_right (f := base) (u := univ) (g := β)
      (w := univ) (y := (0 : ℝ)) (σ := ξ) (uniqueMDiffWithinAt_univ 𝓘(ℝ))
      hβ.mdifferentiableWithinAt (mapsTo_univ _ _) (hIdentity (β 0))
    rw [mfderivWithin_univ] at he
    exact congrArg (fun L ↦ (⟨(β 0).proj, L (1 : ℝ)⟩ : TangentBundle I M)) he
  exact (hFormula β₁ hβ₁).trans ((congrArg₂ lift hPoint hDeriv).trans (hFormula β₂ hβ₂).symm)

private theorem vertex_spray_at_mdifferentiable
    {p : M} (k : TangentSpace I p) {a : ℝ}
    (hDomain : a ∈ (Dg).geodesicDomain ⟨p, k⟩) :
    MDifferentiableAt 𝓘(ℝ, E) I.tangent (fun u : E ↦ maximalIntegralCurve (Dg).geodesicSpray
      (⟨p, u⟩ : TangentBundle I M) a) (show E from k) := by
  letI : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  letI : IsManifold I.tangent ((1 : ℕ∞) : ℕ∞ω) (TangentBundle I M) := by
    have : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 1) M := IsManifold.of_le (n := 3) (by norm_num)
    have : IsManifold I ((1 : ℕ∞) : ℕ∞ω) M := IsManifold.of_le (n := 3) (by norm_num)
    have : ContMDiffVectorBundle ((1 : ℕ∞) : ℕ∞ω) E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    infer_instance
  let kE : E := k
  let initial (u : E) : TangentBundle I M := ⟨p, u⟩
  let G (u : E) := maximalIntegralCurve (Dg).geodesicSpray (initial u) a
  have hInc : ContMDiffAt 𝓘(ℝ, E) I.tangent 1 initial kE :=
    Bundle.contMDiffAt_fiberInclusion_tangentBundle (I := I) p kE
  have hScale : Continuous (fun u : E ↦ a • u) := continuous_const.smul continuous_id
  have hHere : a • kE ∈ (Dg).expDomainAt p :=
    ((Dg).maximalGeodesic_eq_expAt hDomain).1
  have hNear : ∀ᶠ u in 𝓝[(univ : Set E)] kE,
      a ∈ maximalIntegralCurveDomain (Dg).geodesicSpray (initial u) := by
    apply nhdsWithin_le_nhds
    filter_upwards [((Dg).isOpen_expDomainAt p).preimage hScale |>.mem_nhds hHere] with u hu
    have h := ((Dg).mem_geodesicDomain_smul (v := initial u) (a := a) (u := 1)).1
      ((Dg).mem_expDomainAt.1 (show a • u ∈ (Dg).expDomainAt p from hu))
    change a ∈ (Dg).geodesicDomain (initial u)
    simpa only [mul_one] using h
  have hG : MDifferentiableAt 𝓘(ℝ, E) I.tangent G kE :=
    (contMDiffWithinAt_univ.1 (hInc.contMDiffWithinAt.maximalIntegralCurve le_rfl
      (Dg).contMDiff_geodesicSpray_one (mem_univ kE) hNear)).mdifferentiableAt one_ne_zero
  exact hG

/-- The actual tangent-bundle spray at a fixed affine parameter depends on a
    differentiable family of initial directions only through its first derivative
    at the central ray. The comparison family is the affine angular variation. -/
theorem hawking_penrose_vertex_spray_mfderiv_eq_of_initial_derivative
    {p : M} (k w : TangentSpace I p) {a : ℝ}
    (hDomain : a ∈ (Dg).geodesicDomain ⟨p, k⟩)
    {v : ℝ → E} (hv : HasDerivAt v (show E from w) 0) (hv₀ : v 0 = k) :
    MDifferentiableAt 𝓘(ℝ) I.tangent
      (fun r ↦ maximalIntegralCurve (Dg).geodesicSpray (⟨p, v r⟩ : TangentBundle I M) a) 0 ∧
    mfderiv 𝓘(ℝ) I.tangent
      (fun r ↦ maximalIntegralCurve (Dg).geodesicSpray (⟨p, v r⟩ : TangentBundle I M) a) 0 =
    mfderiv 𝓘(ℝ) I.tangent (fun r ↦ maximalIntegralCurve (Dg).geodesicSpray
      (⟨p, k + r • w⟩ : TangentBundle I M) a) 0 := by
  let kE : E := k
  let wE : E := w
  let G (u : E) := maximalIntegralCurve (Dg).geodesicSpray (⟨p, u⟩ : TangentBundle I M) a
  let line (r : ℝ) : E := kE + r • wE
  have hG : MDifferentiableAt 𝓘(ℝ, E) I.tangent G kE :=
    vertex_spray_at_mdifferentiable k hDomain
  have hLine : HasDerivAt line wE 0 := by
    simpa only [line, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const wE).const_add kE
  have hLine₀ : line 0 = kE := by simp [line]
  have hDeriv : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) v 0 = mfderiv 𝓘(ℝ) 𝓘(ℝ, E) line 0 := by
    rw [hv.hasFDerivAt.hasMFDerivAt.mfderiv, hLine.hasFDerivAt.hasMFDerivAt.mfderiv]
  have hvG : MDifferentiableAt 𝓘(ℝ, E) I.tangent G (v 0) := hv₀.symm ▸ hG
  have hLineG : MDifferentiableAt 𝓘(ℝ, E) I.tangent G (line 0) := hLine₀.symm ▸ hG
  refine ⟨hvG.comp 0 hv.hasFDerivAt.hasMFDerivAt.mdifferentiableAt, ?_⟩
  change mfderiv 𝓘(ℝ) I.tangent (G ∘ v) 0 = mfderiv 𝓘(ℝ) I.tangent (G ∘ line) 0
  rw [mfderiv_comp 0 hvG hv.hasFDerivAt.hasMFDerivAt.mdifferentiableAt,
    mfderiv_comp 0 hLineG hLine.hasFDerivAt.hasMFDerivAt.mdifferentiableAt, hDeriv, hv₀, hLine₀]

/-- At the cut parameter, the covariant slope of the affine angular Jacobi
    variation equals the derivative of the actual exponential radial section
    along any differentiable initial-direction family with the same initial
    angular derivative. The section is evaluated before any screen projection. -/
theorem hawking_penrose_vertex_angular_slope_eq_radial_derivative
    {p : M} (k w : TangentSpace I p) {a : ℝ} (ha : 0 < a)
    (hDomain : a ∈ (Dg).geodesicDomain ⟨p, k⟩)
    {v : ℝ → E} (hv : HasDerivAt v (show E from w) 0) (hv₀ : v 0 = k) :
    let Φ (r t : ℝ) := maximalIntegralCurve (Dg).geodesicSpray
      (⟨p, k + r • w⟩ : TangentBundle I M) t
    let γ (t : ℝ) := (Φ 0 t).proj
    let X (t : ℝ) := mfderiv 𝓘(ℝ) I (fun r ↦ (Φ r t).proj) 0 (1 : ℝ)
    let Z (r : ℝ) := (⟨(Dg).expAt p (a • v r),
      mfderiv 𝓘(ℝ, E) I (fun u : E ↦ (Dg).expAt p u) (a • v r) (v r)⟩ : TangentBundle I M)
    (⟨γ a, (Dg).covDerivWithin γ (Icc 0 a) X a⟩ : TangentBundle I M) =
      ⟨(Z 0).proj, (Dg).covDerivWithin (fun r ↦ (Z r).proj) univ (fun r ↦ (Z r).2) 0⟩ := by
  let Φ (r t : ℝ) := maximalIntegralCurve (Dg).geodesicSpray
    (⟨p, k + r • w⟩ : TangentBundle I M) t
  let γ (t : ℝ) := (Φ 0 t).proj
  let X (t : ℝ) := mfderiv 𝓘(ℝ) I (fun r ↦ (Φ r t).proj) 0 (1 : ℝ)
  let β₁ (r : ℝ) := Φ r a
  let β₂ (r : ℝ) := maximalIntegralCurve (Dg).geodesicSpray (⟨p, v r⟩ : TangentBundle I M) a
  let Z (r : ℝ) := (⟨(Dg).expAt p (a • v r),
    mfderiv 𝓘(ℝ, E) I (fun u : E ↦ (Dg).expAt p u) (a • v r) (v r)⟩ : TangentBundle I M)
  have haMem : a ∈ Icc (0 : ℝ) a := right_mem_Icc.2 ha.le
  obtain ⟨hFlow, hDiff, _⟩ := hawking_penrose_vertex_spray_variation (cov := Dg) k w ha.le hDomain
  have hFlow' : ∀ᶠ r in 𝓝[(univ : Set ℝ)] (0 : ℝ),
      IsMIntegralCurveOn (Φ r) (Dg).geodesicSpray (Icc 0 a) := nhdsWithin_le_nhds hFlow
  have hDiff' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) a) :
      MDifferentiableWithinAt 𝓘(ℝ) I.tangent (fun r ↦ Φ r t) univ 0 :=
    (hDiff t ht).mdifferentiableWithinAt
  have hcov := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I (M := M)
  have hSwap := (Dg).covDerivWithin_variation_eq hcov.torsion (mem_univ (0 : ℝ))
    uniqueDiffWithinAt_univ hFlow' hDiff' ha haMem
  have hX : (fun t ↦ mfderivWithin 𝓘(ℝ) I (fun r ↦ (Φ r t).proj) univ 0 (1 : ℝ)) = X := by
    funext t
    rw [mfderivWithin_univ]
  change (Dg).covDerivWithin γ (Icc 0 a)
      (fun t ↦ mfderivWithin 𝓘(ℝ) I (fun r ↦ (Φ r t).proj) univ 0 (1 : ℝ)) a =
    (Dg).covDerivWithin (fun r ↦ (β₁ r).proj) univ (fun r ↦ (β₁ r).2) 0 at hSwap
  rw [hX] at hSwap
  have hβPoint : β₁ 0 = β₂ 0 := by
    change maximalIntegralCurve (Dg).geodesicSpray
        (⟨p, k + (0 : ℝ) • w⟩ : TangentBundle I M) a =
      maximalIntegralCurve (Dg).geodesicSpray (⟨p, v 0⟩ : TangentBundle I M) a
    rw [hv₀, zero_smul, add_zero]
  obtain ⟨hβ₂Diff, hβDeriv⟩ :=
    hawking_penrose_vertex_spray_mfderiv_eq_of_initial_derivative k w hDomain hv hv₀
  have hScale : ContinuousAt (fun r : ℝ ↦ a • v r) 0 := hv.continuousAt.const_smul a
  have hAt : a • v 0 ∈ (Dg).expDomainAt p := by
    rw [hv₀]
    exact ((Dg).maximalGeodesic_eq_expAt hDomain).1
  have hZGerm : β₂ =ᶠ[𝓝 (0 : ℝ)] Z := by
    filter_upwards [hScale.eventually (((Dg).isOpen_expDomainAt p).mem_nhds hAt)] with r hr
    have h := ((Dg).mem_geodesicDomain_smul (v := (⟨p, v r⟩ : TangentBundle I M))
      (a := a) (u := 1)).1
      ((Dg).mem_expDomainAt.1 (show a • v r ∈ (Dg).expDomainAt p from hr))
    have ht : a ∈ (Dg).geodesicDomain (⟨p, v r⟩ : TangentBundle I M) := by
      simpa only [mul_one] using h
    exact hawking_penrose_vertex_spray_eq_exponential_radial_at (show TangentSpace I p from v r) ht
  have hZDiff := hβ₂Diff.congr_of_eventuallyEq hZGerm.symm
  have hZZ := hZGerm.mfderiv_eq (I := 𝓘(ℝ)) (I' := I.tangent)
  change (⟨γ a, (Dg).covDerivWithin γ (Icc 0 a) X a⟩ : TangentBundle I M) = _
  exact (congrArg (TotalSpace.mk' E (γ a)) hSwap).trans
    (hawking_penrose_covDerivWithin_eq_of_tangent_path_derivative
      (hDiff a haMem) hZDiff (hβPoint.trans hZGerm.eq_of_nhds) (hβDeriv.symm.trans hZZ))

/-- The cut tangent and the cut covariant derivative of the normalized radial
    field are the vertex Jacobi value and covariant slope at the same parameter. -/
theorem hawking_penrose_vertex_jacobi_jet_of_regular_optical_cut
    {p : M} (k : TangentSpace I p) {a : ℝ} (ha : 0 < a)
    (hDomain : a ∈ (Dg).geodesicDomain ⟨p, k⟩)
    {f : N → E} (z : N) (hf : MDifferentiableAt J 𝓘(ℝ, E) f z) (hAt : f z = a • k)
    (hCut : ContMDiff J I 1 (fun y ↦ (Dg).expAt p (f y)))
    (hRadial : let ι : C^1⟮J, N; I, M⟯ := ⟨fun y ↦ (Dg).expAt p (f y), hCut⟩
      MDifferentiableAt J (J.prod 𝓘(ℝ, E)) (fun y ↦
        (⟨y, a⁻¹ • (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ (Dg).expAt p u) (f y) (f y))⟩ :
          TotalSpace E (ι *ᵖ (TangentSpace I)))) z)
    (e : TangentSpace J z) :
    let ι : C^1⟮J, N; I, M⟯ := ⟨fun y ↦ (Dg).expAt p (f y), hCut⟩
    let ξ : ∀ y, (ι *ᵖ (TangentSpace I : M → Type _)) y :=
      fun y ↦ a⁻¹ • (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ (Dg).expAt p u) (f y) (f y))
    let w : TangentSpace I p := a⁻¹ • (mfderiv J 𝓘(ℝ, E) f z e : E)
    let Φ (r t : ℝ) := maximalIntegralCurve (Dg).geodesicSpray
      (⟨p, k + r • w⟩ : TangentBundle I M) t
    let γ (t : ℝ) := (Φ 0 t).proj
    let X (t : ℝ) := mfderiv 𝓘(ℝ) I (fun r ↦ (Φ r t).proj) 0 (1 : ℝ)
    ((⟨γ a, X a⟩ : TangentBundle I M) = ⟨ι z, mfderivAlong J I ι z e⟩) ∧
      ((⟨γ a, (Dg).covDerivWithin γ (Icc 0 a) X a⟩ : TangentBundle I M) =
        ⟨ι z, (Dg).pullback ι ξ z e⟩) := by
  let exp (u : E) := (Dg).expAt p u
  let ι : C^1⟮J, N; I, M⟯ := ⟨fun y ↦ exp (f y), hCut⟩
  let ξ : ∀ y, (ι *ᵖ (TangentSpace I : M → Type _)) y :=
    fun y ↦ a⁻¹ • (mfderiv 𝓘(ℝ, E) I exp (f y) (f y))
  let w : TangentSpace I p := a⁻¹ • (mfderiv J 𝓘(ℝ, E) f z e : E)
  let Φ (r t : ℝ) := maximalIntegralCurve (Dg).geodesicSpray
    (⟨p, k + r • w⟩ : TangentBundle I M) t
  let γ (t : ℝ) := (Φ 0 t).proj
  let X (t : ℝ) := mfderiv 𝓘(ℝ) I (fun r ↦ (Φ r t).proj) 0 (1 : ℝ)
  have hA : a • w = (mfderiv J 𝓘(ℝ, E) f z e : E) := by
    change a • (a⁻¹ • (mfderiv J 𝓘(ℝ, E) f z e : E)) = _
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  obtain ⟨_, _, hExpJet⟩ := hawking_penrose_vertex_spray_variation (cov := Dg) k w ha.le hDomain
  have hExpIn : f z ∈ (Dg).expDomainAt p := by
    rw [hAt]
    exact ((Dg).maximalGeodesic_eq_expAt hDomain).1
  have hExp : MDifferentiableAt 𝓘(ℝ, E) I exp (f z) :=
    (((Dg).mdifferentiableOn_expAt p) (f z) hExpIn).mdifferentiableAt
      (((Dg).isOpen_expDomainAt p).mem_nhds hExpIn)
  have hCutValue : mfderivAlong J I ι z e = mfderiv 𝓘(ℝ, E) I exp (f z) (a • w) := by
    change mfderiv J I (exp ∘ f) z e = _
    rw [mfderiv_comp z hExp hf]
    change mfderiv 𝓘(ℝ, E) I exp (f z) (mfderiv J 𝓘(ℝ, E) f z e) = _
    rw [hA]
  have hCutValueBundle :
      (⟨exp (a • k), mfderiv 𝓘(ℝ, E) I exp (a • k) (a • w)⟩ :
        TangentBundle I M) = ⟨ι z, mfderivAlong J I ι z e⟩ := by
    change (⟨exp (a • k), mfderiv 𝓘(ℝ, E) I exp (a • k) (a • w)⟩ :
      TangentBundle I M) = ⟨exp (f z), mfderivAlong J I ι z e⟩
    rw [hCutValue, hAt]
  refine ⟨(hExpJet a (right_mem_Icc.2 ha.le)).trans hCutValueBundle, ?_⟩
  have hz : J.IsInteriorPoint z := BoundarylessManifold.isInteriorPoint
  obtain ⟨c, hc, hcV⟩ := hz.exists_curve_velocity (n := 1) le_rfl e
  have hc₀ : c 0 = z := congrArg TotalSpace.proj hcV
  have hcD : MDifferentiableAt 𝓘(ℝ) J c 0 := hc.mdifferentiableAt one_ne_zero
  have hce : mfderiv 𝓘(ℝ) J c 0 (1 : ℝ) = e :=
    congrArg (fun b : TangentBundle J N ↦ (b.2 : F)) hcV
  have hf' : MDifferentiableAt J 𝓘(ℝ, E) f (c 0) := hc₀.symm ▸ hf
  let v (r : ℝ) : E := a⁻¹ • f (c r)
  have hfc : HasDerivAt (f ∘ c) (mfderiv J 𝓘(ℝ, E) f z e) 0 := by
    have h := (mdifferentiableAt_iff_differentiableAt.1 (hf'.comp 0 hcD)).hasDerivAt
    have hEq : deriv (f ∘ c) 0 = mfderiv J 𝓘(ℝ, E) f z e := by
      have hm : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (f ∘ c) 0 (1 : ℝ) = mfderiv J 𝓘(ℝ, E) f z e := by
        rw [mfderiv_comp 0 hf' hcD]
        change mfderiv J 𝓘(ℝ, E) f (c 0) (mfderiv 𝓘(ℝ) J c 0 (1 : ℝ)) = _
        rw [hce, hc₀]
      rw [mfderiv_eq_fderiv] at hm
      change fderiv ℝ (f ∘ c) 0 1 = _ at hm
      rwa [fderiv_apply_one_eq_deriv] at hm
    rwa [hEq] at h
  have hv : HasDerivAt v w 0 := hfc.const_smul a⁻¹
  have hv₀ : v 0 = k := by
    change a⁻¹ • f (c 0) = k
    rw [hc₀, hAt]
    change a⁻¹ • (a • (show E from k)) = (show E from k)
    rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  have hSlope := hawking_penrose_vertex_angular_slope_eq_radial_derivative k w ha hDomain hv hv₀
  let Z (r : ℝ) := (⟨exp (a • v r), mfderiv 𝓘(ℝ, E) I exp (a • v r) (v r)⟩ : TangentBundle I M)
  have hZ : Z = fun r ↦ (⟨ι (c r), ξ (c r)⟩ : TangentBundle I M) := by
    funext r
    have hu : a • v r = f (c r) := by
      change a • (a⁻¹ • f (c r)) = _
      rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    change (⟨exp (a • v r), mfderiv 𝓘(ℝ, E) I exp (a • v r) (v r)⟩ : TangentBundle I M) =
      ⟨exp (f (c r)), a⁻¹ • (mfderiv 𝓘(ℝ, E) I exp (f (c r)) (f (c r)))⟩
    rw [hu]
    change (⟨exp (f (c r)), mfderiv 𝓘(ℝ, E) I exp (f (c r)) (a⁻¹ • f (c r))⟩ : TangentBundle I M) = _
    let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I exp (f (c r))
    exact congrArg (TotalSpace.mk' E (exp (f (c r)))) (A.map_smul a⁻¹ (f (c r)))
  change (⟨γ a, (Dg).covDerivWithin γ (Icc 0 a) X a⟩ : TangentBundle I M) =
    ⟨(Z 0).proj, (Dg).covDerivWithin (fun r ↦ (Z r).proj) univ (fun r ↦ (Z r).2) 0⟩ at hSlope
  rw [hZ] at hSlope
  have hιDiff : MDifferentiableAt J I ι z := hCut.mdifferentiable one_ne_zero z
  have hFiber := (mdifferentiableAt_section_pullback_iff (f := ι) (σ := ξ) hιDiff).1 hRadial
  have hFiberAt : MDifferentiableAt J I.tangent (fun y ↦
      (⟨ι y, ξ y⟩ : TangentBundle I M)) (c 0) := hc₀.symm ▸ hFiber
  have hPull := (Dg).pullbackWithin_comp_right (f := ι) (u := univ) (g := c)
    (w := univ) (y := (0 : ℝ)) (σ := ξ) (uniqueMDiffWithinAt_univ 𝓘(ℝ))
    hcD.mdifferentiableWithinAt (mapsTo_univ c univ) hFiberAt.mdifferentiableWithinAt
  rw [(Dg).pullbackWithin_univ ι ξ, mfderivWithin_univ] at hPull
  have hCov : (Dg).covDerivWithin (ι ∘ c) univ (fun r ↦ ξ (c r)) 0 =
      (Dg).pullback ι ξ (c 0) (mfderiv 𝓘(ℝ) J c 0 (1 : ℝ)) := by
    exact congrArg (fun L ↦ L (1 : ℝ)) hPull
  refine hSlope.trans ?_
  change (⟨ι (c 0), (Dg).covDerivWithin (ι ∘ c) univ (fun r ↦ ξ (c r)) 0⟩ :
      TangentBundle I M) = _
  rw [hCov, hce, hc₀]

/-- The terminal covariant slope of vertex Jacobi fields is linear in
    the initial angular derivative. The linear map is the pullback
    derivative of the actual endpoint velocity map. -/
theorem hawking_penrose_vertex_angular_slope_is_linear
    {p : M} (k : TangentSpace I p) {a : ℝ} (ha : 0 < a)
    (hDomain : a ∈ (Dg).geodesicDomain ⟨p, k⟩) :
    let γ := (Dg).maximalGeodesic (⟨p, k⟩ : TangentBundle I M)
    ∃ L : TangentSpace I p →L[ℝ] TangentSpace I (γ a), ∀ w : TangentSpace I p,
      let Φ (r t : ℝ) := maximalIntegralCurve (Dg).geodesicSpray
        (⟨p, k + r • w⟩ : TangentBundle I M) t
      let δ (t : ℝ) := (Φ 0 t).proj
      let X (t : ℝ) := mfderiv 𝓘(ℝ) I (fun r ↦ (Φ r t).proj) 0 (1 : ℝ)
      (⟨δ a, (Dg).covDerivWithin δ (Icc 0 a) X a⟩ : TangentBundle I M) = ⟨γ a, L w⟩ := by
  let G (u : E) := maximalIntegralCurve (Dg).geodesicSpray (⟨p, u⟩ : TangentBundle I M) a
  let g (u : E) := (G u).proj
  let σ (u : E) : TangentSpace I (g u) := (G u).2
  let L := (Dg).pullbackWithin 𝓘(ℝ, E) g univ σ (show E from k)
  refine ⟨L, fun w ↦ ?_⟩
  let wE : E := w
  let line (r : ℝ) : E := (show E from k) + r • wE
  let Φ (r t : ℝ) := maximalIntegralCurve (Dg).geodesicSpray
    (⟨p, k + r • w⟩ : TangentBundle I M) t
  let δ (t : ℝ) := (Φ 0 t).proj
  let X (t : ℝ) := mfderiv 𝓘(ℝ) I (fun r ↦ (Φ r t).proj) 0 (1 : ℝ)
  have haMem : a ∈ Icc (0 : ℝ) a := right_mem_Icc.2 ha.le
  obtain ⟨hFlow, hDiff, _⟩ := hawking_penrose_vertex_spray_variation (cov := Dg) k w ha.le hDomain
  have hFlow' : ∀ᶠ r in 𝓝[(univ : Set ℝ)] (0 : ℝ),
      IsMIntegralCurveOn (Φ r) (Dg).geodesicSpray (Icc 0 a) := nhdsWithin_le_nhds hFlow
  have hDiff' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) a) :
      MDifferentiableWithinAt 𝓘(ℝ) I.tangent (fun r ↦ Φ r t) univ 0 :=
    (hDiff t ht).mdifferentiableWithinAt
  have hcov := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I (M := M)
  have hSwap := (Dg).covDerivWithin_variation_eq hcov.torsion
    (mem_univ (0 : ℝ)) uniqueDiffWithinAt_univ hFlow' hDiff' ha haMem
  have hX : (fun t ↦ mfderivWithin 𝓘(ℝ) I (fun r ↦ (Φ r t).proj) univ 0 (1 : ℝ)) = X := by
    funext t
    rw [mfderivWithin_univ]
  change (Dg).covDerivWithin δ (Icc 0 a)
      (fun t ↦ mfderivWithin 𝓘(ℝ) I (fun r ↦ (Φ r t).proj) univ 0 (1 : ℝ)) a =
    (Dg).covDerivWithin (g ∘ line) univ (fun r ↦ σ (line r)) 0 at hSwap
  rw [hX] at hSwap
  have hLine : HasDerivAt line wE 0 := by
    simpa only [line, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const wE).const_add (show E from k)
  have hLine₀ : line 0 = k := by
    change (show E from k) + (0 : ℝ) • wE = (show E from k)
    rw [zero_smul, add_zero]
  have hG : MDifferentiableAt 𝓘(ℝ, E) I.tangent
      (fun u ↦ (⟨g u, σ u⟩ : TangentBundle I M)) (line 0) :=
    hLine₀.symm ▸ vertex_spray_at_mdifferentiable k hDomain
  have hPull := (Dg).pullbackWithin_comp_right (f := g) (u := univ) (g := line)
    (w := univ) (y := (0 : ℝ)) (σ := σ) (uniqueMDiffWithinAt_univ 𝓘(ℝ))
    hLine.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.mdifferentiableWithinAt
    (mapsTo_univ line univ) hG.mdifferentiableWithinAt
  rw [mfderivWithin_univ] at hPull
  have hMv : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) line 0 (1 : ℝ) = wE := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ line 0 1 = wE
    rw [fderiv_apply_one_eq_deriv, hLine.deriv]
  have hSlope : (Dg).covDerivWithin (g ∘ line) univ (fun r ↦ σ (line r)) 0 =
      (Dg).pullbackWithin 𝓘(ℝ, E) g univ σ (line 0) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) line 0 (1 : ℝ)) :=
    congrArg (fun A ↦ A (1 : ℝ)) hPull
  refine (congrArg (TotalSpace.mk' E (δ a)) (hSwap.trans hSlope)).trans ?_
  change (⟨g (line 0), (Dg).pullbackWithin 𝓘(ℝ, E) g univ σ (line 0)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) line 0 (1 : ℝ))⟩ : TangentBundle I M) = _
  rw [hMv, hLine₀]
  rfl

/-- The vertex variation in the initial generator direction is the affine
    dilation. Its covariant slope equals the original geodesic velocity. -/
theorem hawking_penrose_vertex_radial_variation_slope
    {p : M} (k : TangentSpace I p) {a : ℝ} (ha : 0 < a)
    (hDomain : a ∈ (Dg).geodesicDomain ⟨p, k⟩) :
    let Φ (r t : ℝ) := maximalIntegralCurve (Dg).geodesicSpray
      (⟨p, k + r • k⟩ : TangentBundle I M) t
    let γ (t : ℝ) := (Φ 0 t).proj
    let X (t : ℝ) := mfderiv 𝓘(ℝ) I (fun r ↦ (Φ r t).proj) 0 (1 : ℝ)
    (⟨γ a, (Dg).covDerivWithin γ (Icc 0 a) X a⟩ : TangentBundle I M) =
      velocityWithin I ((Dg).maximalGeodesic ⟨p, k⟩) (Icc 0 a) a := by
  let Φ (r t : ℝ) := maximalIntegralCurve (Dg).geodesicSpray
    (⟨p, k + r • k⟩ : TangentBundle I M) t
  let γ (t : ℝ) := (Φ 0 t).proj
  let X (t : ℝ) := mfderiv 𝓘(ℝ) I (fun r ↦ (Φ r t).proj) 0 (1 : ℝ)
  let T (t : ℝ) : TangentSpace I (γ t) := (velocityWithin I γ (Icc 0 a) t).2
  have hDom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) a) : t ∈ (Dg).geodesicDomain ⟨p, k⟩ :=
    ((Dg).ordConnected_geodesicDomain _).out ((Dg).zero_mem_geodesicDomain _) hDomain ht
  have hΦ₀ : Φ 0 = maximalIntegralCurve (Dg).geodesicSpray (⟨p, k⟩ : TangentBundle I M) := by
    unfold Φ
    rw [zero_smul, add_zero]
  have hγ : γ = (Dg).maximalGeodesic (⟨p, k⟩ : TangentBundle I M) := by
    unfold γ
    rw [hΦ₀]
    rfl
  obtain ⟨hFlow, _, hExp⟩ := hawking_penrose_vertex_spray_variation (cov := Dg) k k ha.le hDomain
  have hGeod : (Dg).IsGeodesicOn γ (Icc 0 a) := (hFlow.self_of_nhds).isGeodesicOn_proj
    (uniqueDiffOn_Icc ha)
  have hT := hGeod.isParallelOn_velocityWithin
  have hField (t : ℝ) (ht : t ∈ Icc (0 : ℝ) a) : X t = t • T t := by
    have hv := (hFlow.self_of_nhds).velocityWithin_proj_eq ht (uniqueDiffOn_Icc ha t ht)
    change velocityWithin I γ (Icc 0 a) t = Φ 0 t at hv
    rw [hΦ₀] at hv
    have hRad := hv.trans (hawking_penrose_vertex_spray_eq_exponential_radial_at k (hDom t ht))
    let L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I (fun u : E ↦ (Dg).expAt p u) (t • k)
    have he : (⟨γ t, X t⟩ : TangentBundle I M) = ⟨(Dg).expAt p (t • k), L (t • k)⟩ :=
      hExp t ht
    have hMap := congrArg (fun u : E ↦ (⟨(Dg).expAt p (t • k), u⟩ : TangentBundle I M))
      (L.map_smul t (show E from k))
    exact TotalSpace.mk_inj.mp (he.trans (hMap.trans
      (congrArg (fun P : TangentBundle I M ↦
        (⟨P.proj, t • P.2⟩ : TangentBundle I M)) hRad.symm)))
  have haMem : a ∈ Icc (0 : ℝ) a := right_mem_Icc.2 ha.le
  have hUnique := uniqueDiffOn_Icc ha a haMem
  have hd := (Dg).covDerivWithin_congr_of_mem hField haMem
  change (Dg).covDerivWithin γ (Icc 0 a) X a =
    (Dg).covDerivWithin γ (Icc 0 a) (fun t ↦ t • T t) a at hd
  have hSmul := (Dg).covDerivWithin_smul (γ := γ) (σ := T) (a := id)
    hUnique (hT.1 a haMem) differentiableAt_id.differentiableWithinAt
  change (Dg).covDerivWithin γ (Icc 0 a) (fun t ↦ t • T t) a =
    a • (Dg).covDerivWithin γ (Icc 0 a) T a + derivWithin id (Icc 0 a) a • T a at hSmul
  have hZero : (Dg).covDerivWithin γ (Icc 0 a) T a = 0 := hT.2 a haMem
  rw [hZero, (hasDerivAt_id a).hasDerivWithinAt.derivWithin hUnique,
    smul_zero, zero_add, one_smul] at hSmul
  change (⟨γ a, (Dg).covDerivWithin γ (Icc 0 a) X a⟩ : TangentBundle I M) = _
  exact (congrArg (TotalSpace.mk' E (γ a)) (hd.trans hSmul)).trans
    (congrArg (fun δ : ℝ → M ↦ velocityWithin I δ (Icc 0 a) a) hγ)

/-- Regular optical reconvergence supplies negative vertex Jacobi expansion
    on the same affine cut. The proof transports the terminal value and slope,
    removes the generator components, and preserves the numerical trace. -/
theorem hawking_penrose_negative_vertex_jacobi_expansion_of_regular_optical
    (o : TimeOrientation I M) {p : M} {k : TangentSpace I p}
    (hk : IsNull k) (hComplete : (Dg).geodesicDomain ⟨p, k⟩ = univ)
    (hdim : finrank ℝ E = finrank ℝ F + 2)
    (hOptical : hawkingPenroseOpticalNullRayData (N := N) o J p k) :
    HawkingPenroseVertexNegativeJacobiExpansion k := by
  classical
  obtain ⟨a, f, z, _, ha, hAt, hf, hRange, _, _, hSmooth, hRadial, e, hCutGram, hTrace⟩ :=
    hOptical
  let exp (v : E) := (Dg).expAt p v
  let ι : C^1⟮J, N; I, M⟯ := ⟨fun y ↦ exp (f y), hSmooth.of_le (by norm_num)⟩
  let ξ : ∀ y, (ι *ᵖ (TangentSpace I : M → Type _)) y :=
    fun y ↦ a⁻¹ • (mfderiv 𝓘(ℝ, E) I exp (f y) (f y))
  let d := finrank ℝ F
  let γ := (Dg).maximalGeodesic (⟨p, k⟩ : TangentBundle I M)
  let vertexMetric : PseudoInnerProductSpace ℝ (TangentSpace I p) := inferInstance
  let terminalMetric : PseudoInnerProductSpace ℝ (TangentSpace I (γ a)) := inferInstance
  letI : T2Space (TangentBundle I M) := FiberBundle.t2Space_totalSpace
  letI : NormedAddCommGroup (TangentSpace I p) := inferInstanceAs (NormedAddCommGroup E)
  letI : NormedSpace ℝ (TangentSpace I p) := inferInstanceAs (NormedSpace ℝ E)
  letI : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  letI : NormedAddCommGroup (TangentSpace I (γ a)) := inferInstanceAs (NormedAddCommGroup E)
  letI : NormedSpace ℝ (TangentSpace I (γ a)) := inferInstanceAs (NormedSpace ℝ E)
  letI : FiniteDimensional ℝ (TangentSpace I (γ a)) := inferInstanceAs (FiniteDimensional ℝ E)
  let W (i : Fin d) : TangentSpace I p := a⁻¹ • (mfderiv J 𝓘(ℝ, E) f z (e i) : E)
  let Jall (w : TangentSpace I p) (t : ℝ) : TangentSpace I (γ t) :=
    mfderiv 𝓘(ℝ, E) I exp (t • k) (t • w)
  have hRank : finrank ℝ E - 2 = d := by dsimp only [d]; omega
  have hFrame := hawking_penrose_nonempty_vertex_screen_frame hk hComplete
  rw [hRank] at hFrame
  obtain ⟨P⟩ := hFrame
  have haMem : a ∈ Icc (0 : ℝ) a := right_mem_Icc.2 ha.le
  have hDom (t : ℝ) : t ∈ (Dg).geodesicDomain ⟨p, k⟩ := by rw [hComplete]; exact mem_univ _
  obtain ⟨hGeo, hZeroVel⟩ := (Dg).isGeodesicOn_maximalGeodesic ⟨p, k⟩
    ⟨0, hDom 0, a, hDom a, ha.ne⟩
  rw [hComplete] at hGeo hZeroVel
  let T (t : ℝ) : TangentSpace I (γ t) := (velocity I γ t).2
  have hZero : velocity I γ 0 = (⟨p, k⟩ : TangentBundle I M) :=
    (congrFun (velocityWithin_univ (I := I) γ) 0).symm.trans hZeroVel
  have hT : (Dg).IsParallelOn γ univ T := by
    refine hGeo.isParallelOn_velocityWithin.congr fun t _ ↦ ?_
    exact TotalSpace.mk_inj.mp (congrFun (velocityWithin_univ (I := I) γ) t).symm
  let hm := isPseudoMetricCompatible_pseudoLeviCivitaConnection I (M := M)
  have hInitialOrth (i : Fin d) : pseudoInner ℝ k (P.initial i) = 0 :=
    (pseudoInner_eq_of_tangentBundle_eq hZero (P.initial_eq i)).symm.trans
      ((real_pseudoInner_comm _ _).trans (P.orthogonal i))
  have hInitialGram (i j : Fin d) :
      pseudoInner ℝ (P.initial i) (P.initial j) = if i = j then -1 else 0 :=
    (pseudoInner_eq_of_tangentBundle_eq (P.initial_eq i) (P.initial_eq j)).symm.trans (P.gram i j)
  have hFOrth (t : ℝ) (i : Fin d) : pseudoInner ℝ (T t) (P.field i t) = 0 :=
    (hm.inner_eq_of_isParallelOn ordConnected_univ hT (P.parallel i)
      (mem_univ 0) (mem_univ t)).trans ((real_pseudoInner_comm _ _).trans (P.orthogonal i))
  have hFGram (t : ℝ) (i j : Fin d) :
      pseudoInner ℝ (P.field i t) (P.field j t) = if i = j then -1 else 0 :=
    (hm.inner_eq_of_isParallelOn ordConnected_univ (P.parallel i) (P.parallel j)
      (mem_univ 0) (mem_univ t)).trans (P.gram i j)
  have hNull (t : ℝ) : IsNull (T t) := by
    refine ⟨(hm.inner_eq_of_isParallelOn ordConnected_univ hT hT (mem_univ 0) (mem_univ t)).trans
      ((pseudoInner_eq_of_tangentBundle_eq hZero hZero).trans hk.1), ?_⟩
    intro hZeroT
    letI : ContMDiffCovariantDerivative Dg 0 := (Dg).contMDiffCovariantDerivative_zero_of_one
    have hCurve := hGeo.contMDiffOn_one uniqueDiffOn_univ
    have hZeroPar := (Dg).isParallelOn_zero (hCurve.mdifferentiableOn one_ne_zero)
    have hZeroAt := hT.eqOn hZeroPar ordConnected_univ hCurve (mem_univ t) hZeroT 0 (mem_univ 0)
    have he : (⟨γ 0, (0 : TangentSpace I (γ 0))⟩ : TangentBundle I M) = ⟨p, k⟩ :=
      (congrArg (TotalSpace.mk' E (γ 0)) hZeroAt.symm).trans hZero
    have hBase := congrArg TotalSpace.proj he
    exact hk.2 (TotalSpace.mk_inj.mp (he.symm.trans
      (congrArg (fun q : M ↦ (⟨q, 0⟩ : TangentBundle I M)) hBase)))
  have hDim0 : d = finrank ℝ (NullScreen k) := by
    rw [finrank_nullScreen hk]
    exact hRank.symm
  have hDimA : d = finrank ℝ (NullScreen (T a)) := by
    rw [finrank_nullScreen (hNull a)]
    exact hRank.symm
  have hv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) a) : velocityWithin I γ (Icc 0 a) t = velocity I γ t := by
    rw [velocityWithin_subset (subset_univ (Icc (0 : ℝ) a)) (uniqueDiffOn_Icc ha t ht)
      (hGeo.mdifferentiableWithinAt (mem_univ t)), velocityWithin_univ]
  have hJexp (w : TangentSpace I p) (t : ℝ) :
      (⟨γ t, Jall w t⟩ : TangentBundle I M) = hawkingPenroseVertexExponentialField k w t := by
    change (⟨γ t, mfderiv 𝓘(ℝ, E) I exp (t • k) (t • w)⟩ : TangentBundle I M) = _
    exact congrArg (fun x : M ↦
      (⟨x, (mfderiv 𝓘(ℝ, E) I exp (t • k) (t • w) : E)⟩ : TangentBundle I M))
      ((Dg).maximalGeodesic_eq_expAt (hDom t)).2
  obtain ⟨L, hL⟩ := hawking_penrose_vertex_angular_slope_is_linear k ha (hDom a)
  have hSlope (w : TangentSpace I p) : (Dg).covDerivWithin γ (Icc 0 a) (Jall w) a = L w := by
    let Φ (r t : ℝ) := maximalIntegralCurve (Dg).geodesicSpray
      (⟨p, k + r • w⟩ : TangentBundle I M) t
    let δ (t : ℝ) := (Φ 0 t).proj
    let X (t : ℝ) := mfderiv 𝓘(ℝ) I (fun r ↦ (Φ r t).proj) 0 (1 : ℝ)
    have hδ : δ = γ := by
      unfold δ Φ γ
      rw [zero_smul, add_zero]
      rfl
    obtain ⟨_, _, hJet⟩ := hawking_penrose_vertex_spray_variation (cov := Dg) k w ha.le (hDom a)
    have hEq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) a) : X t = Jall w t :=
      congrArg (fun b : TangentBundle I M ↦ (b.2 : E)) (hJet t ht)
    have he := (Dg).covDerivWithin_congr_of_mem (γ := δ) hEq haMem
    have hSlopeL : (Dg).covDerivWithin δ (Icc 0 a) X a = L w :=
      congrArg (fun b : TangentBundle I M ↦ (b.2 : E)) (hL w)
    rw [← hδ]
    exact he.symm.trans hSlopeL
  have hRadialL : L k = T a := by
    have h := (hL k).symm.trans (hawking_penrose_vertex_radial_variation_slope k ha (hDom a))
    rw [hv a haMem] at h
    exact TotalSpace.mk_inj.mp h
  have hW (j : Fin d) : pseudoInner ℝ k (W j) = 0 := by
    have hz : J.IsInteriorPoint z := BoundarylessManifold.isInteriorPoint
    obtain ⟨c, hc, hcv⟩ := hz.exists_curve_velocity (n := 1) le_rfl (e j)
    have hcz : c 0 = z := congrArg TotalSpace.proj hcv
    have hce : mfderiv 𝓘(ℝ) J c 0 (1 : ℝ) = e j :=
      congrArg (fun b : TangentBundle J N ↦ (b.2 : F)) hcv
    have hcd := hc.mdifferentiableAt one_ne_zero
    have hfd : MDifferentiableAt J 𝓘(ℝ, E) f (c 0) := hcz.symm ▸ hf z
    have hfc := (mdifferentiableAt_iff_differentiableAt.1 (hfd.comp 0 hcd)).hasDerivAt
    have hDeriv : deriv (f ∘ c) 0 = mfderiv J 𝓘(ℝ, E) f z (e j) := by
      have hm : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (f ∘ c) 0 (1 : ℝ) = mfderiv J 𝓘(ℝ, E) f z (e j) := by
        rw [mfderiv_comp 0 hfd hcd]
        change mfderiv J 𝓘(ℝ, E) f (c 0) (mfderiv 𝓘(ℝ) J c 0 (1 : ℝ)) = _
        rw [hce, hcz]
      rw [mfderiv_eq_fderiv] at hm
      change fderiv ℝ (f ∘ c) 0 1 = _ at hm
      rwa [fderiv_apply_one_eq_deriv] at hm
    rw [hDeriv] at hfc
    have hOrth := hawking_penrose_null_angular_orthogonal (p := p)
      hfc (show (f ∘ c) 0 = a • k by exact (congrArg f hcz).trans hAt)
      (Eventually.of_forall fun r ↦ (hRange (c r)).2.2.1)
    let u : TangentSpace I p := mfderiv J 𝓘(ℝ, E) f z (e j)
    have hNorm : pseudoInner ℝ (a • k) u = a * pseudoInner ℝ k u :=
      real_pseudoInner_smul_left a k u
    have hu := (mul_eq_zero.mp (hNorm.symm.trans hOrth)).resolve_left ha.ne'
    change pseudoInner ℝ k (a⁻¹ • u) = 0
    rw [pseudoInner_smul_right, hu, mul_zero]
  have hTransverse (w : TangentSpace I p) (hw : pseudoInner ℝ k w = 0) :
      pseudoInner ℝ (T a) (Jall w a) = 0 ∧ pseudoInner ℝ (T a) (L w) = 0 := by
    let Φ (r t : ℝ) := maximalIntegralCurve (Dg).geodesicSpray
      (⟨p, k + r • w⟩ : TangentBundle I M) t
    let δ (t : ℝ) := (Φ 0 t).proj
    let X (t : ℝ) := mfderiv 𝓘(ℝ) I (fun r ↦ (Φ r t).proj) 0 (1 : ℝ)
    have hδ : δ = γ := by
      unfold δ Φ γ
      rw [zero_smul, add_zero]
      rfl
    obtain ⟨_, _, hJet⟩ := hawking_penrose_vertex_spray_variation (cov := Dg) k w ha.le (hDom a)
    obtain ⟨_, _, hIntrinsic⟩ :=
      hawking_penrose_vertex_intrinsic_jacobi
        (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I (M := M)) k w hw ha (hDom a)
    have hEq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) a) : X t = Jall w t :=
      congrArg (fun b : TangentBundle I M ↦ (b.2 : E)) (hJet t ht)
    have hTAt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) a) :
        (velocityWithin I δ (Icc 0 a) t).2 = T t := by
      rw [hδ, hv t ht]
    have hPair (t : ℝ) (ht : t ∈ Icc (0 : ℝ) a) :
        pseudoInner ℝ (velocityWithin I δ (Icc 0 a) t).2 (X t) = 0 := (hIntrinsic t ht).2.2.2
    have hGeoδ : (Dg).IsGeodesicOn δ (Icc 0 a) := hδ.symm ▸
      (hGeo.mono (subset_univ _) (uniqueDiffOn_Icc ha))
    have hTδ := hGeoδ.isParallelOn_velocityWithin
    have hDeriv := hm.derivWithin_inner_covDerivWithin (uniqueDiffOn_Icc ha a haMem)
      (hTδ.1 a haMem) (hIntrinsic a haMem).1
    have hDerivativeZero :
        derivWithin (fun t ↦ pseudoInner ℝ (velocityWithin I δ (Icc 0 a) t).2 (X t))
          (Icc 0 a) a = 0 :=
      (derivWithin_congr hPair (hPair a haMem)).trans (by simp)
    have hDL : (Dg).covDerivWithin δ (Icc 0 a) X a = L w :=
      congrArg (fun b : TangentBundle I M ↦ (b.2 : E)) (hL w)
    change derivWithin (fun t ↦ pseudoInner ℝ (velocityWithin I δ (Icc 0 a) t).2 (X t))
      (Icc 0 a) a =
      pseudoInner ℝ ((Dg).covDerivWithin δ (Icc 0 a)
        (fun t ↦ (velocityWithin I δ (Icc 0 a) t).2) a) (X a) +
      pseudoInner ℝ (velocityWithin I δ (Icc 0 a) a).2 ((Dg).covDerivWithin δ (Icc 0 a) X a) at hDeriv
    rw [hDerivativeZero, hTδ.2 a haMem, pseudoInner_zero_left, zero_add, hDL] at hDeriv
    constructor
    · have h := hPair a haMem
      rw [hTAt a haMem, hEq a haMem] at h
      change pseudoInner ℝ (E := TangentSpace I (δ a)) (T a) (Jall w a) = 0 at h
      rwa [hδ] at h
    · rw [hTAt a haMem] at hDeriv
      change 0 = pseudoInner ℝ (E := TangentSpace I (δ a)) (T a) (L w) at hDeriv
      rw [hδ] at hDeriv
      exact hDeriv.symm
  let Vbase : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I exp (a • k)
  let Vmap : TangentSpace I p →L[ℝ] TangentSpace I (γ a) :=
    Vbase.comp (a • ContinuousLinearMap.id ℝ E)
  have hVal (w : TangentSpace I p) : Vmap w = Jall w a := rfl
  have hRadialV : Vmap k = a • T a := by
    have hs := hawking_penrose_vertex_spray_eq_exponential_radial_at k (hDom a)
    have hCentral := isMIntegralCurveOn_maximalIntegralCurve
      (Dg).contMDiff_geodesicSpray_one (⟨p, k⟩ : TangentBundle I M)
    have hDomIcc : Icc 0 a ⊆ (Dg).geodesicDomain (⟨p, k⟩ : TangentBundle I M) :=
      fun t _ ↦ hDom t
    have hVel := (hCentral.mono hDomIcc).velocityWithin_proj_eq haMem (uniqueDiffOn_Icc ha a haMem)
    have he : (T a : E) = mfderiv 𝓘(ℝ, E) I exp (a • k) k :=
      congrArg (fun b : TangentBundle I M ↦ (b.2 : E)) ((hv a haMem).symm.trans (hVel.trans hs))
    rw [hVal]
    change Vbase (a • (show E from k)) = _
    have hMap := Vbase.map_smul a (show E from k)
    exact hMap.trans (congrArg (fun u : E ↦ a • u) he.symm)
  let C : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ -pseudoInner ℝ (W j) (P.initial i)
  let A : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ -pseudoInner ℝ (Jall (P.initial j) a) (P.field i a)
  let U : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ -pseudoInner ℝ (L (P.initial j)) (P.field i a)
  have hBasisChange (B : TangentSpace I p →L[ℝ] TangentSpace I (γ a))
      (hRad : ∀ i, pseudoInner ℝ (B k) (P.field i a) = 0) (i j : Fin d) :
      -pseudoInner ℝ (B (W j)) (P.field i a) =
        (Matrix.of (fun l m ↦ -pseudoInner ℝ (B (P.initial m)) (P.field l a)) * C) i j := by
    letI : PseudoInnerProductSpace ℝ E := vertexMetric
    obtain ⟨r, hr⟩ := hawking_penrose_screen_vector_eq_coordinates_add_generator (V := E)
      P.initial hDim0 hInitialOrth hInitialGram (W j) (hW j)
    let Bmodel : E →L[ℝ] E := B
    have hc : (W j : E) = (∑ l, C l j • (P.initial l : E)) + r • (k : E) := hr
    let col (l : Fin d) : E := C l j • (P.initial l : E)
    let radial : E := r • (k : E)
    have hSum : Bmodel (∑ l, col l) = ∑ l, C l j • Bmodel (P.initial l) :=
      (map_sum Bmodel col Finset.univ).trans
        (Finset.sum_congr rfl fun l _ ↦ Bmodel.map_smul (C l j) (show E from P.initial l))
    have he : Bmodel (W j) = (∑ l, C l j • Bmodel (P.initial l)) + r • Bmodel k :=
      (congrArg (fun u : E ↦ Bmodel u) hc).trans
        ((Bmodel.map_add (∑ l, col l) radial).trans
          (congrArg₂ (fun x y : E ↦ x + y) hSum (Bmodel.map_smul r (show E from k))))
    let inner : E →L[ℝ] E →L[ℝ] ℝ := pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I (γ a))
    let pair : E →L[ℝ] ℝ := -(inner.flip (P.field i a))
    change pair (Bmodel (W j)) = _
    rw [he, map_add, map_sum, map_smul, Matrix.mul_apply]
    have hz : pair (Bmodel k) = 0 := neg_eq_zero.mpr (hRad i)
    rw [hz, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    exact mul_comm _ _
  let X (i : Fin d) := Jall (W i) a
  let Y (i : Fin d) := L (W i)
  have hOptValue (i : Fin d) :
      (⟨γ a, X i⟩ : TangentBundle I M) = ⟨ι z, mfderivAlong J I ι z (e i)⟩ := by
    obtain ⟨hc, _⟩ := hawking_penrose_vertex_jacobi_jet_of_regular_optical_cut (N := N)
      k ha (hDom a) z (hf z) hAt (hSmooth.of_le (by norm_num)) hRadial (e i)
    obtain ⟨_, _, hJet⟩ :=
      hawking_penrose_vertex_spray_variation (cov := Dg) k (W i) ha.le (hDom a)
    exact (hJexp (W i) a).trans ((hJet a haMem).symm.trans hc)
  have hOptSlope (i : Fin d) :
      (⟨γ a, Y i⟩ : TangentBundle I M) = ⟨ι z, (Dg).pullback ι ξ z (e i)⟩ := by
    obtain ⟨_, hc⟩ := hawking_penrose_vertex_jacobi_jet_of_regular_optical_cut (N := N)
      k ha (hDom a) z (hf z) hAt (hSmooth.of_le (by norm_num)) hRadial (e i)
    exact (hL (W i)).symm.trans hc
  have hX i : pseudoInner ℝ (T a) (X i) = 0 := (hTransverse (W i) (hW i)).1
  have hY i : pseudoInner ℝ (T a) (Y i) = 0 := (hTransverse (W i) (hW i)).2
  have hXGram (i j : Fin d) : pseudoInner ℝ (X i) (X j) = if i = j then -1 else 0 :=
    (pseudoInner_eq_of_tangentBundle_eq (hOptValue i) (hOptValue j)).trans (hCutGram i j)
  have hTrace' : 0 < ∑ i, pseudoInner ℝ (Y i) (X i) := by
    have he : (∑ i : Fin d, pseudoInner ℝ (Y i) (X i)) =
        ∑ i : Fin d, pseudoInner ℝ ((Dg).pullback ι ξ z (e i)) (mfderivAlong J I ι z (e i)) :=
      Finset.sum_congr rfl fun i _ ↦ pseudoInner_eq_of_tangentBundle_eq (hOptSlope i) (hOptValue i)
    exact he.symm ▸ hTrace
  have hValue (i j : Fin d) : -pseudoInner ℝ (X j) (P.field i a) = (A * C) i j :=
    hBasisChange Vmap (fun l ↦ by
      rw [hRadialV, real_pseudoInner_smul_left, hFOrth, mul_zero]) i j
  have hDeriv (i j : Fin d) : -pseudoInner ℝ (Y j) (P.field i a) = (U * C) i j :=
    hBasisChange L (fun l ↦ by rw [hRadialL, hFOrth]) i j
  have hTransport : ∃ R : Matrix (Fin d) (Fin d) ℝ, A * R = 1 ∧
      trace (U * R) = -∑ i, pseudoInner ℝ (E := TangentSpace I (γ a)) (Y i) (X i) := by
    letI : PseudoInnerProductSpace ℝ E := terminalMetric
    exact hawking_penrose_cut_trace_eq_vertex_jacobi_trace_of_coordinates (V := E)
      (P.field · a) hDimA (hFOrth a) (hFGram a) X Y hX hY hXGram A U C hValue hDeriv
  obtain ⟨R, hR, hTraceR⟩ := hTransport
  refine ⟨d, P, a, ha, fun i ↦ Jall (P.initial i), fun i t _ ↦ hJexp _ t, R, hR, ?_⟩
  have hU : (fun i j ↦ -pseudoInner ℝ
      ((Dg).covDerivWithin γ (Icc 0 a) (Jall (P.initial j)) a) (P.field i a) :
        Matrix (Fin d) (Fin d) ℝ) = U := by
    ext i j
    exact congrArg (fun v ↦ -pseudoInner ℝ v (P.field i a)) (hSlope (P.initial j))
  change trace (Matrix.of (fun i j ↦ -pseudoInner ℝ
    ((Dg).covDerivWithin γ (Icc 0 a) (Jall (P.initial j)) a) (P.field i a)) * R) < 0
  rw [hU]
  change trace (U * R) < 0
  rw [hTraceR]
  exact neg_neg_of_pos hTrace'

/-- The regular optical point condition implies the cut-free point alternative
    under null completeness, transferring the negative expansion on each cut. -/
theorem hawking_penrose_point_jacobi_alternative_of_optical
    (o : TimeOrientation I M) {p : M}
    (hOptical : hawkingPenrosePointOpticalAlternative (N := N) o J p)
    (hComplete : ∀ k ∈ hawkingPenrosePointNullDirections o p, (Dg).geodesicDomain ⟨p, k⟩ = univ) :
    HawkingPenrosePointJacobiAlternative o p := by
  intro k hk
  have hDomain := hComplete k hk
  change @Norm.norm E inferInstance k = 1 ∧ k ∈ o.coneStructure.cone p ∧ pseudoInner ℝ k k = 0 at hk
  obtain ⟨hdim, hRays⟩ := hOptical
  rcases hRays k hk with hOpticalRay | hExit
  · exact Or.inr (Or.inr (hawking_penrose_negative_vertex_jacobi_expansion_of_regular_optical
      o ⟨hk.2.2, fun hz ↦ o.coneStructure.blunt p (hz ▸ hk.2.1)⟩ hDomain hdim hOpticalRay))
  · exact Or.inl hExit

end Manifold

end Coelestis.GeneralRelativity
