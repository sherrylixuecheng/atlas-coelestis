import CoelestisStatements.AdvancedQuantum.AharonovBohmCartesianGaugeCore
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.Constructions.SumProd

/-!
# QA-11 · Integer winding unitary on punctured planar Lebesgue space

Multiplication by the Cartesian phase transports wave functions of the
two fluxes `α` and `α + m` for the convention
`Π_v(α) = -i ∂_v - α Im(conj z * v)/|z|²`. On the ambient complex L²
space it is a complex linear isometric equivalence. The inverse
multiplies by the opposite winding phase. Both equalities are stated
almost everywhere for the restriction of planar Lebesgue measure.

Each smooth compact core wave function and its kinetic expression belong
to the L² space and determine a unique pair in the core graph.
The same unitary transports the graph represented by smooth
compact core wave functions and the corresponding Cartesian kinetic
expressions. The product homeomorphism transports the closure of this
relation. Self-adjoint domains at the puncture and planar scattering
require additional results.

Physical background: Y. Aharonov and D. Bohm (1959),
doi:10.1103/physrev.115.485. Catalogue parent QA-11.
Written by GPT-6.2 Sol medium.
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology
set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

/-- Planar Lebesgue measure restricted to the complement of the origin. -/
noncomputable abbrev abPuncturedVolume : Measure ℂ :=
  volume.restrict ({0}ᶜ : Set ℂ)

/-- The ambient wave-function space of the punctured plane. -/
noncomputable abbrev ABPlaneL2 := Lp ℂ 2 abPuncturedVolume

/-- Pairs represented by a compact core wave function and its kinetic expression. -/
def abCartesianCoreGraph (α : ℝ) : Set (ABPlaneL2 × ABPlaneL2) :=
  {p | ∃ ψ : ℂ → ℂ, abCartesianCore ψ ∧
    (p.1 : ℂ → ℂ) =ᵐ[abPuncturedVolume] ψ ∧
    (p.2 : ℂ → ℂ) =ᵐ[abPuncturedVolume] abCartesianKinetic α ψ}

theorem ab_cartesian_L2_gauge (m : ℤ) :
    ∃ U : ABPlaneL2 ≃ₗᵢ[ℂ] ABPlaneL2,
      (∀ f : ABPlaneL2, (U f : ℂ → ℂ) =ᵐ[abPuncturedVolume]
        fun z => abCartesianGaugePhase m z * f z) ∧
      (∀ f : ABPlaneL2, (U.symm f : ℂ → ℂ) =ᵐ[abPuncturedVolume]
        fun z => abCartesianGaugePhase (-m) z * f z) := by
  sorry

theorem ab_cartesian_L2_core_graph_exists (α : ℝ) (ψ : ℂ → ℂ)
    (hψ : abCartesianCore ψ) :
    ∃ f g : ABPlaneL2, (f : ℂ → ℂ) =ᵐ[abPuncturedVolume] ψ ∧
      (g : ℂ → ℂ) =ᵐ[abPuncturedVolume] abCartesianKinetic α ψ ∧
      (f, g) ∈ abCartesianCoreGraph α := by
  sorry

theorem ab_cartesian_L2_core_graph_single_valued (α : ℝ) {f g g' : ABPlaneL2}
    (h : (f, g) ∈ abCartesianCoreGraph α)
    (h' : (f, g') ∈ abCartesianCoreGraph α) : g = g' := by
  sorry

theorem ab_cartesian_L2_gauge_core_graph (α : ℝ) (m : ℤ) :
    ∃ U : ABPlaneL2 ≃ₗᵢ[ℂ] ABPlaneL2,
      (∀ f : ABPlaneL2, (U f : ℂ → ℂ) =ᵐ[abPuncturedVolume]
        fun z => abCartesianGaugePhase m z * f z) ∧
      (fun p : ABPlaneL2 × ABPlaneL2 => (U p.1, U p.2)) '' abCartesianCoreGraph α =
        abCartesianCoreGraph (α + (m : ℝ)) ∧
      (fun p : ABPlaneL2 × ABPlaneL2 => (U p.1, U p.2)) '' closure (abCartesianCoreGraph α) =
        closure (abCartesianCoreGraph (α + (m : ℝ))) := by
  sorry

end Coelestis.AdvancedQuantum
