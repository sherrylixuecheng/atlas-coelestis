import CoelestisStatements.GeneralRelativity.HawkingPenroseTrappedHorismos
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
  sorry

/-- For nonzero `k`, the generic tensor is nonzero exactly when its
underlying bilinear pairing is nonzero on two vectors of `kᗮ`. -/
theorem hawking_penrose_genericTensor_ne_zero_iff_transverse
    (B : LinearMap.BilinForm ℝ V) {k : V} (hk : k ≠ 0) :
    hawkingPenroseGenericTensor B k ≠ 0 ↔
      ∃ u ∈ orthogonalHyperplane k, ∃ w ∈ orthogonalHyperplane k, B u w ≠ 0 := by
  sorry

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
  sorry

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
  sorry

end TrappedSurface

end Coelestis.GeneralRelativity
