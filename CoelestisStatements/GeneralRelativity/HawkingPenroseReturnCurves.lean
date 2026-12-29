import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.InextendibleLimit
import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Ladder
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.CausalDisplacement
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.CausalPlain

/-!
# GR-14 · Splitting causal returns at a first exit

In a causal Lorentzian manifold, failure of strong causality at a point
gives a limiting causal prefix from the point to a distinct first-exit
limit. The two-ended limit theorem on the suffixes gives a past-inextendible
curve ending at the point and a future-inextendible curve starting at the
exit limit. Closure of the reversed causal relation across the two rays
excludes any timelike shortcut from one ray to the other.

Gluing the prefix and the rays gives an achronal bi-inextendible
causal curve through the point. Global affine geodesic reparametrization
and the curvature obstruction are separate steps. No global hyperbolicity
hypothesis is used.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Bundle Set Filter Manifold
open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Manifold Topology ContDiff

namespace Coelestis.GeneralRelativity

/-- A continuous return exiting a closed neighborhood has a first boundary point. -/
theorem return_curve_first_exit
    {X : Type*} [TopologicalSpace X] {K : Set X} {γ : ℝ → X}
    (hK : IsClosed K) (hγ : ContinuousOn γ (Icc 0 1))
    (hStart : γ 0 ∈ interior K) (hEnd : γ 1 ∈ interior K)
    (hExit : ∃ t ∈ Icc (0 : ℝ) 1, γ t ∉ K) :
    ∃ t ∈ Ioo (0 : ℝ) 1, γ t ∈ K \ interior K ∧ MapsTo γ (Icc 0 t) K := by
  sorry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [TopologicalSpace.MetrizableSpace M] [SigmaCompactSpace M]
  [IsManifold I 3 M] [BoundarylessManifold I M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] (o : TimeOrientation I M)
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

local notation "cones" => TimeOrientation.coneStructure o

/-- Failure of strong causality in the causal case gives two ordered inextendible rays
    joined by a finite causal connector, with no chronological shortcut between them. -/
theorem hawking_penrose_return_rays
    (hcov : cov.IsPseudoLeviCivitaConnection) (hCausal : (cones).IsCausal)
    {p : M} (hFail : ¬ (cones).IsStronglyCausalAt p) :
    ∃ q, p ≠ q ∧ (cones).CausalPrec p q ∧
      ∃ (past : C(Iic (0 : ℝ), M)) (future : C(Ici (0 : ℝ), M)),
        past ⟨0, self_mem_Iic⟩ = p ∧ future ⟨0, self_mem_Ici⟩ = q ∧
        (cones).IsCausalCurveOn (IicExtend past) (Iic 0) ∧
        IsPastInextendibleOn (IicExtend past) (Iic 0) ∧
        (cones).IsCausalCurveOn (IciExtend future) (Ici 0) ∧
        IsFutureInextendibleOn (IciExtend future) (Ici 0) ∧
        ∀ s t, (future t, past s) ∈ closure {x : M × M | (cones).CausalLE x.1 x.2} ∧
          ¬ (cones).ChronoLT (past s) (future t) := by
  sorry

/-- A point of failed strong causality in a causal spacetime lies on an
    achronal causal curve with neither a past endpoint nor a future endpoint. -/
theorem hawking_penrose_achronal_causal_line_of_not_stronglyCausalAt
    (hcov : cov.IsPseudoLeviCivitaConnection) (hCausal : (cones).IsCausal)
    {p : M} (hFail : ¬ (cones).IsStronglyCausalAt p) :
    ∃ γ : ℝ → M, γ 0 = p ∧ (cones).IsCausalCurveOn γ univ ∧
      IsPastInextendibleOn γ univ ∧ IsFutureInextendibleOn γ univ ∧
      ∀ s t, ¬ (cones).ChronoLT (γ s) (γ t) := by
  sorry

end Coelestis.GeneralRelativity
