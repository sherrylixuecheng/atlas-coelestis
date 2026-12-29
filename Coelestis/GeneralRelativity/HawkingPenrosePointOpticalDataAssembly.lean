import Coelestis.GeneralRelativity.HawkingPenrosePointCompactHorismosAssembly

/-!
# GR-14 · Regular optical data at a point null cone

The angular map is normalized by a fixed linear functional on the vertex
tangent space. The regular cut is the image under the point exponential.
The per-ray data record the sign of the covariant radial optical trace
evaluated in a negative-orthonormal tangent basis to that cut.

This module shares the precise optical predicates between the regular-cut
and cut-free vertex Jacobi proofs. Written by GPT-6.2 Sol medium.
-/
set_option autoImplicit false

open Set Filter Manifold Bundle Module
open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Topology Manifold ContDiff

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 3 M] [BoundarylessManifold I M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] (o : TimeOrientation I M)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [BoundarylessManifold J N]

local notation "Dg" => pseudoLeviCivitaConnection I M
local notation "cones" => TimeOrientation.coneStructure o



/-- A differentiable null family has tangent orthogonal to its radial direction,
    before applying the exponential. -/
theorem hawking_penrose_null_angular_orthogonal
    {p : M} {v w : TangentSpace I p} {c : ℝ → E}
    (hc : HasDerivAt c w 0) (hAt : c 0 = v)
    (hNull : ∀ᶠ r in 𝓝 (0 : ℝ), pseudoInner ℝ (E := TangentSpace I p) (c r) (c r) = 0) :
    pseudoInner ℝ v w = 0 := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I p)
  have hDeriv := B.hasDerivAt_of_bilinear (fun _ ↦ hc) (fun _ ↦ hc)
  have hZero : HasDerivAt (fun r ↦ B (c r) (c r)) 0 0 :=
    (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hNull
  have hSum := hDeriv.unique hZero
  change B (c 0) w + B w (c 0) = 0 at hSum
  rw [hAt] at hSum
  have hPair : pseudoInner ℝ v w + pseudoInner ℝ w v = 0 := hSum
  have hComm : pseudoInner ℝ w v = pseudoInner ℝ v w := real_pseudoInner_comm v w
  rw [hComm] at hPair
  linarith

variable (J) in
/-- Optical reconvergence along one generator, measured before making a
    spacelike cut. The normalized angular family lies in the null tangent
    cone, its exponential is regular and twice differentiable, and the
    projected covariant derivative of the affine radial field has negative
    trace in the metric `-g`. -/
def hawkingPenroseOpticalNullRayData (p : M) (k : TangentSpace I p) : Prop :=
  ∃ (a : ℝ) (f : N → E) (z : N) (L : TangentSpace I p →L[ℝ] ℝ),
    0 < a ∧ f z = a • k ∧ MDifferentiable J 𝓘(ℝ, E) f ∧
    (∀ y, f y ∈ interior ((Dg).expDomainAt p) ∧ f y ∈ (cones).cone p ∧
      pseudoInner ℝ (E := TangentSpace I p) (f y) (f y) = 0 ∧ L (f y) = 1) ∧
    (∀ y, Function.Injective (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ (Dg).expAt p u) (f y))) ∧
    (∀ y, Function.Injective (mfderiv J 𝓘(ℝ, E) f y)) ∧
    ∃ hSmooth : ContMDiff J I 2 (fun y ↦ (Dg).expAt p (f y)),
      let ι := fun y : N ↦ (Dg).expAt p (f y)
      let ι₁ : C^1⟮J, N; I, M⟯ := ⟨ι, hSmooth.of_le (by norm_num)⟩
      let ξ : ∀ y, (ι *ᵖ (TangentSpace I : M → Type _)) y :=
        fun y ↦ a⁻¹ • (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ (Dg).expAt p u) (f y) (f y))
      MDifferentiableAt J (J.prod 𝓘(ℝ, E))
        (fun y ↦ (⟨y, ξ y⟩ : TotalSpace E (ι₁ *ᵖ (TangentSpace I)))) z ∧
      ∃ e : Basis (Fin (finrank ℝ F)) ℝ (TangentSpace J z),
        (∀ i j, pseudoInner ℝ (mfderivAlong J I ι z (e i)) (mfderivAlong J I ι z (e j)) =
          if i = j then -1 else 0) ∧
        0 < ∑ i, pseudoInner ℝ ((Dg).pullback ι₁ ξ z (e i)) (mfderivAlong J I ι z (e i))

variable (J) in
/-- The point optical condition requires negative trace on regular angular
    data only for those rays without a chronological exit. -/
def hawkingPenrosePointOpticalAlternative (p : M) : Prop :=
  finrank ℝ E = finrank ℝ F + 2 ∧
  ∀ k ∈ hawkingPenrosePointNullDirections o p,
    hawkingPenroseOpticalNullRayData (N := N) o J p k ∨
      ∃ t : ℝ, 0 < t ∧ (cones).ChronoLT p ((Dg).maximalGeodesic ⟨p, k⟩ t)

end Coelestis.GeneralRelativity
