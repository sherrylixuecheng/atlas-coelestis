import Coelestis.GeneralRelativity.HawkingPenroseTrappedHorismos
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.ScreenCurvature

/-!
# GR-14 · Classical genericity and intrinsic transverse curvature

Write `κ(u) = g(k,u)` and `A(u,w) = g(R(u,k)k,w)`, using the
vendor curvature convention for `R`. Normalize each antisymmetrization
by a factor of one half. With these conventions the four-slot evaluation
of `k_[a R_{b]cd[e} k_{f]} k^c k^d` is the explicit scalar expression
below. It is `-A(κ(a)b - κ(b)a, κ(c)d - κ(d)c) / 4`.

Each wedge vector lies in `kᗮ`. For nonzero `k`, nondegeneracy gives
a vector `n` with `κ(n) = 1`; every vector of `kᗮ` is the wedge of
`n` with that vector. Thus nonzero antisymmetrization and nonzero
transverse tidal pairing are equivalent. For the Levi-Civita connection
the pairing is the nondegenerate screen metric applied to the descended
curvature operator. This treats timelike and null velocities in the
same calculation.

The final theorem substitutes this classical generic-form assumption
into the globally hyperbolic trapped-surface result, without a chart
covering or noncompact Cauchy-surface assumption. The weak causal
hypotheses of the general Hawking–Penrose theorem remain outside its scope.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Bundle Set Manifold TopologicalSpace
open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Manifold Topology ContDiff

namespace Coelestis.GeneralRelativity

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [PseudoInnerProductSpace ℝ V]

/-- Contraction of the wedge of two vectors with the metric dual of `k`. -/
noncomputable def hawkingPenroseWedgeVector (k x y : V) : V :=
  pseudoInner ℝ k x • y - pseudoInner ℝ k y • x

/-- Four-slot evaluation of the classical double antisymmetrization, with
`B(u,w) = g(R(u,k)k,w)` in the curvature interpretation. -/
noncomputable def hawkingPenroseGenericTensor (B : LinearMap.BilinForm ℝ V)
    (k a b c d : V) : ℝ :=
  (pseudoInner ℝ k a * (B b c * pseudoInner ℝ k d - B b d * pseudoInner ℝ k c) -
   pseudoInner ℝ k b * (B a c * pseudoInner ℝ k d - B a d * pseudoInner ℝ k c)) / 4

/-- The normalized double antisymmetrization is the signed tidal pairing
of two metric-dual wedge contractions. -/
theorem hawking_penrose_genericTensor_eq_wedge
    (B : LinearMap.BilinForm ℝ V) (k a b c d : V) :
    hawkingPenroseGenericTensor B k a b c d =
      -B (hawkingPenroseWedgeVector k a b) (hawkingPenroseWedgeVector k c d) / 4 := by
  simp only [hawkingPenroseGenericTensor, hawkingPenroseWedgeVector,
    LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right,
    LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
  ring

/-- For nonzero `k`, the generic tensor is nonzero exactly when its
underlying bilinear pairing is nonzero on two vectors of `kᗮ`. -/
theorem hawking_penrose_genericTensor_ne_zero_iff_transverse
    (B : LinearMap.BilinForm ℝ V) {k : V} (hk : k ≠ 0) :
    hawkingPenroseGenericTensor B k ≠ 0 ↔
      ∃ u ∈ orthogonalHyperplane k, ∃ w ∈ orthogonalHyperplane k, B u w ≠ 0 := by
  have hWedge (a b : V) : hawkingPenroseWedgeVector k a b ∈ orthogonalHyperplane k := by
    apply mem_orthogonal_span_singleton.mpr
    simp only [hawkingPenroseWedgeVector, pseudoInner_sub_right, pseudoInner_smul_right]
    ring
  constructor
  · intro hTensor
    have hEval : ∃ a b c d, hawkingPenroseGenericTensor B k a b c d ≠ 0 := by
      by_contra! h
      apply hTensor
      funext a b c d
      exact h a b c d
    obtain ⟨a, b, c, d, hEval⟩ := hEval
    refine ⟨hawkingPenroseWedgeVector k a b, hWedge a b,
      hawkingPenroseWedgeVector k c d, hWedge c d, fun hPair ↦ hEval ?_⟩
    rw [hawking_penrose_genericTensor_eq_wedge, hPair, neg_zero, zero_div]
  · rintro ⟨u, hu, w, hw, hPair⟩
    have hDual : ∃ z : V, pseudoInner ℝ k z ≠ 0 := by
      by_contra! h
      exact hk (PseudoInnerProductSpace.pseudoInner_nondegenerate (𝕜 := ℝ) k
        (fun z ↦ by simpa only [pseudoInnerSL_apply] using h z))
    obtain ⟨z, hz⟩ := hDual
    let n := (pseudoInner ℝ k z)⁻¹ • z
    have hn : pseudoInner ℝ k n = 1 := by
      change pseudoInner ℝ k ((pseudoInner ℝ k z)⁻¹ • z) = 1
      rw [pseudoInner_smul_right, inv_mul_cancel₀ hz]
    have hRealize (v : V) (hv : v ∈ orthogonalHyperplane k) :
        hawkingPenroseWedgeVector k n v = v := by
      simp [hawkingPenroseWedgeVector, hn, mem_orthogonal_span_singleton.mp hv]
    have hEval : hawkingPenroseGenericTensor B k n u n w ≠ 0 := by
      rw [hawking_penrose_genericTensor_eq_wedge, hRealize u hu, hRealize w hw]
      exact div_ne_zero (neg_ne_zero.mpr hPair) (by norm_num)
    intro hZero
    exact hEval (by simp only [hZero, Pi.zero_apply])

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 3 M] [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]

section Curvature

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]

/-- The bilinear tidal pairing with the vendor sign convention,
`A(u,w) = g(R(u,k)k,w)`. -/
noncomputable def hawkingPenroseTidalPairing (x : M) (k : TangentSpace I x) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I x)).toBilinForm.compLeft
    (cov.tidalMap x k)

/-- The classical generic tensor at a nonzero velocity is nonzero
exactly when the intrinsic transverse curvature operator is nonzero. -/
theorem hawking_penrose_genericTensor_ne_zero_iff_screenCurvature
    (hm : cov.IsPseudoMetricCompatible) {x : M} {k : TangentSpace I x} (hk : k ≠ 0) :
    hawkingPenroseGenericTensor (hawkingPenroseTidalPairing cov x k) k ≠ 0 ↔
      screenCurvature hm x k ≠ 0 := by
  rw [hawking_penrose_genericTensor_ne_zero_iff_transverse _ hk]
  have hPair (u w : orthogonalHyperplane k) :
      hawkingPenroseTidalPairing cov x k u w =
        screenMetric k (screenCurvature hm x k (Submodule.Quotient.mk u))
          (Submodule.Quotient.mk w) := by
    rw [screenCurvature_mk]
    rfl
  constructor
  · rintro ⟨u, hu, w, hw, h⟩ hZero
    apply h
    rw [hPair ⟨u, hu⟩ ⟨w, hw⟩, hZero]
    simp
  · intro hNonzero
    have hImage : ∃ z : NullScreen k, screenCurvature hm x k z ≠ 0 := by
      by_contra! h
      exact hNonzero (LinearMap.ext fun z ↦ by simpa only [LinearMap.zero_apply] using h z)
    obtain ⟨z, hz⟩ := hImage
    have hWitness : ∃ y : NullScreen k, screenMetric k (screenCurvature hm x k z) y ≠ 0 := by
      by_contra! h
      exact hz ((nondegenerate_screenMetric k).1 _ h)
    obtain ⟨y, hy⟩ := hWitness
    obtain ⟨u, hu⟩ := (screenLine k).mkQ_surjective z
    obtain ⟨w, hw⟩ := (screenLine k).mkQ_surjective y
    have hu' : (Submodule.Quotient.mk u : NullScreen k) = z := hu
    have hw' : (Submodule.Quotient.mk w : NullScreen k) = y := hw
    refine ⟨u, u.property, w, w.property, ?_⟩
    rw [hPair u w, hu', hw']
    exact hy

end Curvature

section TrappedSurface

variable [BoundarylessManifold I M] [TopologicalSpace.MetrizableSpace M] [IsLorentzian I M]
  (o : TimeOrientation I M)

local notation "Dg" => pseudoLeviCivitaConnection I M
local notation "cones" => TimeOrientation.coneStructure o

/-- Under the classical generic tensor condition, a closed future trapped
surface and causal convergence imply causal geodesic incompleteness in
the globally hyperbolic setting. -/
theorem hawking_penrose_incomplete_of_trapped_surface_classical_generic
    (hGH : (cones).IsGloballyHyperbolic)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
    {ι : N → M} (hTrapped : o.IsClosedFutureTrappedSurface J ι)
    (hRicci : ∀ x (k : TangentSpace I x), IsCausal k → 0 ≤ (Dg).ricci x k k)
    (hGeneric : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      (Dg).geodesicDomain v = univ →
      ∃ t, let γ := (Dg).maximalGeodesic v
           let k := (velocity I γ t).2
           hawkingPenroseGenericTensor (hawkingPenroseTidalPairing Dg (γ t) k) k ≠ 0) :
    ∃ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj ∧ (Dg).geodesicDomain v ≠ univ := by
  refine hawking_penrose_incomplete_of_trapped_surface_globally_hyperbolic
    o hGH hTrapped hRicci ?_
  intro v hv hc
  obtain ⟨t, ht⟩ := hGeneric v hv hc
  let γ := (Dg).maximalGeodesic v
  let k : TangentSpace I (γ t) := (velocity I γ t).2
  have hTensor : hawkingPenroseGenericTensor (hawkingPenroseTidalPairing Dg (γ t) k) k ≠ 0 := ht
  have hk : k ≠ 0 := fun hZero ↦ hTensor (by
    funext a b c d
    simp only [hawkingPenroseGenericTensor, hZero, pseudoInner_zero_left, zero_mul,
      sub_self, zero_div, Pi.zero_apply])
  exact ⟨t, (hawking_penrose_genericTensor_ne_zero_iff_screenCurvature Dg
    (isPseudoMetricCompatible_pseudoLeviCivitaConnection I) hk).mp hTensor⟩

end TrappedSurface

end Coelestis.GeneralRelativity
