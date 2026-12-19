import CoelestisStatements.Microstructure.GrooveKernelEquation
import CoelestisStatements.Microstructure.GrooveKernelMass
import CoelestisStatements.Microstructure.GrooveKernelSolution

/-!
# MK-22 · Existence of a linear Mullins groove on the half-line

Choose the unit-time multiplier exp(-(2πξ)^4). The Schwartz transform
provides the moments, regularity and decay required by the tail construction.
This solves the small-slope surface-diffusion problem for any prescribed
root slope and B > 0. It does not assert uniqueness without energy hypotheses.
-/

set_option autoImplicit false
open Real MeasureTheory Filter
open scoped SchwartzMap Topology
namespace Coelestis.Microstructure

theorem groove_solution_exists {B : ℝ} (hB : 0 < B) (s : ℝ) :
    ∃ h : ℝ → ℝ → ℝ, GrooveSolution B s h := by
  sorry

end Coelestis.Microstructure
