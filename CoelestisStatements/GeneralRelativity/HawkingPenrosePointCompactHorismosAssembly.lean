import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NullGenerator

/-!
# GR-14 · Compact point horismos from null reconvergence

The unit future null directions in the tangent fibre are compact.
Chronological exit is open in the direction and propagates forward.
A finite subcover therefore gives a uniform affine bound and the
point horismos is the compact image up to that bound minus the open
chronological future. Single-point null geodesic rigidity supplies
all horismos points in the exponential image.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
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

local notation "Dg" => pseudoLeviCivitaConnection I M
local notation "cones" => TimeOrientation.coneStructure o

/-- Unit future null initial directions at one spacetime point. The norm is the
    auxiliary norm on the model space of the tangent fibre. -/
def hawkingPenrosePointNullDirections (p : M) : Set (TangentSpace I p) :=
  {k | @Norm.norm E inferInstance k = 1 ∧ k ∈ (cones).cone p ∧ pseudoInner ℝ k k = 0}

/-- The normalized directions form a compact set in the finite-dimensional tangent fibre. -/
theorem hawking_penrose_isCompact_point_null_directions (p : M) :
    IsCompact (hawkingPenrosePointNullDirections o p) := by
  sorry

/-- Chronological exit of every initial null direction gives a single finite affine
    bound for the point horismos and expresses it as a closed subset of a compact image. -/
theorem hawking_penrose_isCompact_point_horismos_of_null_exit
    (p : M)
    (hComplete : ∀ k ∈ hawkingPenrosePointNullDirections o p,
      (Dg).geodesicDomain ⟨p, k⟩ = univ)
    (hExit : ∀ k ∈ hawkingPenrosePointNullDirections o p,
      ∃ t : ℝ, 0 < t ∧ (cones).ChronoLT p ((Dg).maximalGeodesic ⟨p, k⟩ t)) :
    IsCompact ((cones).horismosFuture {p}) := by
  sorry

end Coelestis.GeneralRelativity
