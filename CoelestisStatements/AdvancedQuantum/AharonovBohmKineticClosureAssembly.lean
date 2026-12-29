import CoelestisStatements.AdvancedQuantum.AharonovBohmPuncturedCoreDense
import CoelestisStatements.AdvancedQuantum.AharonovBohmCartesianMomentumSymmetry
import Mathlib.MeasureTheory.Function.L2Space
import Physlib.QuantumMechanics.Operators.Symmetric

/-!
# QA-11 · Closability of the minimal magnetic kinetic graph

The Cartesian kinetic expression on smooth compactly supported
wave functions away from the origin defines a densely defined
complex linear partial operator on the punctured planar L² space.
The two directional magnetic momentum pairings give symmetry on
this domain. Physlib's densely defined symmetric operator theorem
gives closability of this exact graph.

Physical background: Y. Aharonov and D. Bohm (1959),
doi:10.1103/physrev.115.485. This result concerns the minimal
graph. A self-adjoint realization and scattering require separate
domain and asymptotic analysis. Catalogue parent QA-11.
Written by GPT-6.2 Sol medium.
-/

open Complex MeasureTheory Set Filter
open scoped ComplexConjugate ContDiff InnerProductSpace LinearPMap
set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

theorem ab_cartesian_kinetic_core_closable (α : ℝ) :
    ∃ T : ABPlaneL2 →ₗ.[ℂ] ABPlaneL2, (T.graph : Set (ABPlaneL2 × ABPlaneL2)) =
      abCartesianCoreGraph α ∧ T.HasDenseDomain ∧ T.IsSymmetric ∧ T.IsClosable := by
  sorry

end Coelestis.AdvancedQuantum
