import CoelestisStatements.GeneralRelativity.HawkingPenroseCausalDisconnectionCoreAssembly
import CoelestisStatements.GeneralRelativity.HawkingPenrosePointCompactHorismosAssembly
import CoelestisStatements.GeneralRelativity.HawkingPenrosePointJacobi

/-!
# GR-14 · Hawking–Penrose with the vertex Jacobi point alternative

The point condition is measured from the differential of the point
exponential. Each normalized null ray has a chronological exit, a
transverse focal hit, or negative regular screen Jacobi expansion.
The latter uses the trace of the covariant slope multiplied by the
inverse of the screen value. The formulation uses no spacelike cut
or divergence of a differentiable angular null field.

The other two alternatives are the compact achronal edgeless set and
closed trapped surface. Point reconvergence and trapping may occur
in either time orientation. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Manifold Bundle Filter Matrix Module
open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Manifold ContDiff Topology

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 3 M] [BoundarylessManifold I M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M]

local notation "Dg" => pseudoLeviCivitaConnection I M
local notation "ray[" p "," k "]" =>
  CovariantDerivative.maximalGeodesic Dg (⟨p, k⟩ : TangentBundle I M)

/-- Parallel negative-orthonormal screen frame on a complete vertex ray.
    The initial vectors are written in the tangent fibre at the vertex. -/
structure HawkingPenroseVertexScreenFrame {p : M} (k : TangentSpace I p) (d : ℕ) where
  field : Fin d → ∀ t, TangentSpace I (ray[p, k] t)
  initial : Fin d → TangentSpace I p
  initial_eq : ∀ i, (⟨ray[p, k] 0, field i 0⟩ : TangentBundle I M) = ⟨p, initial i⟩
  parallel : ∀ i, (Dg).IsParallelOn (ray[p, k]) univ (field i)
  dimension : Module.finrank ℝ E = d + 2
  gram : ∀ i j, pseudoInner ℝ (field i 0) (field j 0) = if i = j then -1 else 0
  orthogonal : ∀ i, pseudoInner ℝ (field i 0) (velocity I (ray[p, k]) 0).2 = 0

/-- Every complete Lorentzian null ray has a frame of the rank used by
    the focal and regular Jacobi measurements. -/
theorem hawking_penrose_nonempty_vertex_screen_frame {p : M} {k : TangentSpace I p}
    (hk : IsNull k) (hComplete : (Dg).geodesicDomain ⟨p, k⟩ = univ) :
    Nonempty (HawkingPenroseVertexScreenFrame k (Module.finrank ℝ E - 2)) := by
  sorry

/-- The actual differential of the exponential with respect to a vertex
    direction, written as a tangent-bundle vector. -/
noncomputable def hawkingPenroseVertexExponentialField
    {p : M} (k w : TangentSpace I p) (t : ℝ) : TangentBundle I M :=
  ⟨(Dg).expAt p (t • k), mfderiv 𝓘(ℝ, E) I (fun u : E ↦ (Dg).expAt p u) (t • k) (t • w)⟩

/-- A nontrivial transverse angular mode has zero projected value at a
    positive affine parameter. -/
def HawkingPenroseVertexScreenHit {p : M} (k : TangentSpace I p) : Prop :=
  ∃ d : ℕ, ∃ F : HawkingPenroseVertexScreenFrame k d, ∃ a : ℝ, 0 < a ∧
    ∃ w : TangentSpace I p, pseudoInner ℝ k w = 0 ∧
      (∃ i, pseudoInner ℝ w (F.initial i) ≠ 0) ∧
      ∃ v : TangentSpace I (ray[p, k] a),
        (⟨ray[p, k] a, v⟩ : TangentBundle I M) = hawkingPenroseVertexExponentialField k w a ∧
        ∀ i, pseudoInner ℝ v (F.field i a) = 0

/-- The regular screened exponential has negative Jacobi expansion at a
    positive affine parameter. The normalized trace uses the covariant slope
    on the same interval on which the exponential columns are specified. -/
def HawkingPenroseVertexNegativeJacobiExpansion {p : M} (k : TangentSpace I p) : Prop :=
  ∃ d : ℕ, ∃ F : HawkingPenroseVertexScreenFrame k d, ∃ a : ℝ, 0 < a ∧
    ∃ J : Fin d → ∀ t, TangentSpace I (ray[p, k] t),
      (∀ i t, t ∈ Icc (0 : ℝ) a → (⟨ray[p, k] t, J i t⟩ : TangentBundle I M) =
        hawkingPenroseVertexExponentialField k (F.initial i) t) ∧
      let A : Matrix (Fin d) (Fin d) ℝ := fun j i ↦ -pseudoInner ℝ (J i a) (F.field j a)
      let U : Matrix (Fin d) (Fin d) ℝ :=
        fun j i ↦ -pseudoInner ℝ ((Dg).covDerivWithin (ray[p, k]) (Icc 0 a) (J i) a) (F.field j a)
      ∃ R : Matrix (Fin d) (Fin d) ℝ, A * R = 1 ∧ Matrix.trace (U * R) < 0

/-- Each normalized null generator exits chronologically or reconverges
    according to the point-exponential screen test. -/
def HawkingPenrosePointJacobiAlternative (o : TimeOrientation I M) (p : M) : Prop :=
  ∀ k ∈ hawkingPenrosePointNullDirections o p,
    (∃ t : ℝ, 0 < t ∧ o.coneStructure.ChronoLT p (ray[p, k] t)) ∨
    HawkingPenroseVertexScreenHit k ∨ HawkingPenroseVertexNegativeJacobiExpansion k

section Parent

variable [TopologicalSpace.MetrizableSpace M] [SigmaCompactSpace M]

/-- Under causal completeness, all point Jacobi routes give a common compact
    future horismos via the compact set of normalized directions. -/
theorem hawking_penrose_isCompact_point_horismos_of_jacobi_alternative
    (o : TimeOrientation I M) {p : M} (hPoint : HawkingPenrosePointJacobiAlternative o p)
    (hComplete : ∀ k ∈ hawkingPenrosePointNullDirections o p, (Dg).geodesicDomain ⟨p, k⟩ = univ)
    (hRicci : ∀ x (w : TangentSpace I x), IsCausal w → 0 ≤ (Dg).ricci x w w) :
    IsCompact (o.coneStructure.horismosFuture {p}) := by
  sorry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]

/-- The three Hawking–Penrose alternatives with cut-free point reconvergence
    measured by the vertex Jacobi field. The point assertion uses screened
    exponential focality and the regular Jacobi trace. -/
theorem hawking_penrose_incomplete_of_three_jacobi_alternatives
    (o : TimeOrientation I M)
    (hChronology : o.coneStructure.IsChronological)
    (hRicci : ∀ x (k : TangentSpace I x), IsCausal k → 0 ≤ (Dg).ricci x k k)
    (hGeneric : ∀ v : TangentBundle I M, IsCausal v.2 → (Dg).geodesicDomain v = univ →
      ∃ t, let γ := (Dg).maximalGeodesic v
           let k := (velocity I γ t).2
           hawkingPenroseGenericTensor (hawkingPenroseTidalPairing Dg (γ t) k) k ≠ 0)
    (hAlternative :
      (∃ S : Set M, IsCompact S ∧ S.Nonempty ∧ o.coneStructure.IsAchronal S ∧
        hawkingPenroseCausalEdge o.coneStructure S = ∅) ∨
      (∃ ι : N → M, o.IsClosedFutureTrappedSurface J ι ∨ (-o).IsClosedFutureTrappedSurface J ι) ∨
      (∃ p : M, HawkingPenrosePointJacobiAlternative o p ∨
        HawkingPenrosePointJacobiAlternative (-o) p)) :
    ∃ v : TangentBundle I M, IsCausal v.2 ∧ (Dg).geodesicDomain v ≠ univ := by
  sorry

end Parent

end Coelestis.GeneralRelativity
