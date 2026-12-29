import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Identification of rotation-invariant vector-spin laws by local Gram laws

On each finite set of sites, the Gram matrix separates full orthogonal orbits. A Haar-averaged
test function therefore factors continuously through the Gram image. Thus the joint law of
all inner products on each finite set of sites determines the rotation-invariant law.

The hypotheses describe a compact group covering the full orthogonal group on the real
single-spin space and its action on the unit sphere. For periodic FSS limits, equality of the
local Gram laws across subsequences remains a model-specific input.

Catalogue family CP-18. Written by GPT-6.2 Sol medium.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace Coelestis.CriticalPhenomena

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Equal Gram matrices of finite tuples imply the tuples differ by an orthogonal map. -/
theorem fss_finite_gram_eq_imp_exists_orthogonal {ι : Type*} [Fintype ι]
    (x y : ι → E) (hGram : ∀ i j, ⟪x i, x j⟫_ℝ = ⟪y i, y j⟫_ℝ) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i, U (x i) = y i := by
  sorry

local notation "Spin" => Metric.sphere (0 : E) 1

/-- The local tuple of all pairwise spin inner products. -/
def fssLocalSpinGram {ι : Type*} (x : ι → Spin) : ι → ι → ℝ :=
  fun i j => ⟪(x i : E), (x j : E)⟫_ℝ

variable [MeasurableSpace E] [BorelSpace E]

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]

/-- A full-orthogonal-invariant law of a finite spin tuple is determined by its joint Gram law. -/
theorem fss_finite_rotationInvariant_eq_of_gram {ι : Type*} [Fintype ι]
    (haar : Measure G) [IsProbabilityMeasure haar] [haar.IsMulRightInvariant]
    (R : G → E ≃ₗᵢ[ℝ] E) (hFull : Function.Surjective R)
    (act : G → Spin → Spin) (hAct : Continuous (Function.uncurry act))
    (hAction : ∀ a b s, act a (act b s) = act (a * b) s)
    (hCoord : ∀ g s, (act g s : E) = R g (s : E))
    (μ ν : Measure (ι → Spin)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ g, μ.map (fun x i => act g (x i)) = μ)
    (hν : ∀ g, ν.map (fun x i => act g (x i)) = ν)
    (hGram : μ.map fssLocalSpinGram = ν.map fssLocalSpinGram) :
    μ = ν := by
  sorry

/-- Equality of all finite Gram laws identifies a full-orthogonal-invariant spin law. -/
theorem fss_rotationInvariant_eq_of_finite_gram {S : Type*}
    (haar : Measure G) [IsProbabilityMeasure haar] [haar.IsMulRightInvariant]
    (R : G → E ≃ₗᵢ[ℝ] E) (hFull : Function.Surjective R)
    (act : G → Spin → Spin) (hAct : Continuous (Function.uncurry act))
    (hAction : ∀ a b s, act a (act b s) = act (a * b) s)
    (hCoord : ∀ g s, (act g s : E) = R g (s : E))
    (μ ν : Measure (S → Spin)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ g, μ.map (fun x i => act g (x i)) = μ)
    (hν : ∀ g, ν.map (fun x i => act g (x i)) = ν)
    (hGram : ∀ I : Finset S,
      (μ.map I.restrict).map fssLocalSpinGram = (ν.map I.restrict).map fssLocalSpinGram) :
    μ = ν := by
  sorry

end Coelestis.CriticalPhenomena
