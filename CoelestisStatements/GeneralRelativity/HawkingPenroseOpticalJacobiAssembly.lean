import CoelestisStatements.GeneralRelativity.HawkingPenroseJacobiParent
import CoelestisStatements.GeneralRelativity.HawkingPenrosePointOpticalDataAssembly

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
  sorry

/-- A transverse vector is the sum of its screen coordinates plus a
    multiple of the null generator, with no choice of a second null vector. -/
theorem hawking_penrose_screen_vector_eq_coordinates_add_generator
    (F : Fin d → V) (hDimension : d = finrank ℝ (NullScreen k))
    (hOrthogonal : ∀ i, pseudoInner ℝ k (F i) = 0)
    (hGram : ∀ i j, pseudoInner ℝ (F i) (F j) = if i = j then -1 else 0)
    (x : V) (hx : pseudoInner ℝ k x = 0) :
    ∃ r : ℝ, x = (∑ i, (-pseudoInner ℝ x (F i)) • F i) + r • k := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- Regular optical reconvergence supplies negative vertex Jacobi expansion
    on the same affine cut. The proof transports the terminal value and slope,
    removes the generator components, and preserves the numerical trace. -/
theorem hawking_penrose_negative_vertex_jacobi_expansion_of_regular_optical
    (o : TimeOrientation I M) {p : M} {k : TangentSpace I p}
    (hk : IsNull k) (hComplete : (Dg).geodesicDomain ⟨p, k⟩ = univ)
    (hdim : finrank ℝ E = finrank ℝ F + 2)
    (hOptical : hawkingPenroseOpticalNullRayData (N := N) o J p k) :
    HawkingPenroseVertexNegativeJacobiExpansion k := by
  sorry

/-- The regular optical point condition implies the cut-free point alternative
    under null completeness, transferring the negative expansion on each cut. -/
theorem hawking_penrose_point_jacobi_alternative_of_optical
    (o : TimeOrientation I M) {p : M}
    (hOptical : hawkingPenrosePointOpticalAlternative (N := N) o J p)
    (hComplete : ∀ k ∈ hawkingPenrosePointNullDirections o p, (Dg).geodesicDomain ⟨p, k⟩ = univ) :
    HawkingPenrosePointJacobiAlternative o p := by
  sorry

end Manifold

end Coelestis.GeneralRelativity
