import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Weak jump of a single scalar denominator (QF-139)

For the reciprocal scalar denominator, take the upper prescription minus the lower one,
with the (+i\varepsilon) denominator first. At a fixed real pole the imaginary part of
this jump converges weakly to (-2\pi) times a Dirac evaluation against every bounded
continuous real test function. The proof rescales the Cauchy kernel and applies dominated
convergence using its exact integral. The result concerns the real denominator variable.
Energy-shell selection and discontinuities of loop-integrated amplitudes require further
arguments.
-/

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- The difference of the regulated reciprocal denominators, in upper-minus-lower order. -/
noncomputable def scalarPropagatorJump (x ε : ℝ) : ℂ :=
  ((x : ℂ) + (ε : ℂ) * Complex.I)⁻¹ - ((x : ℂ) - (ε : ℂ) * Complex.I)⁻¹

/-- The imaginary part of the regulated jump is minus twice the Cauchy kernel. -/
theorem scalarPropagatorJump_im (x : ℝ) (ε : ℝ) :
    (scalarPropagatorJump x ε).im = -2 * ε / (x ^ 2 + ε ^ 2) := by
  sorry

open scoped BoundedContinuousFunction in
/-- Upper-minus-lower reciprocal prescriptions converge weakly to (-2\pi i) times
evaluation at the pole against bounded continuous real test functions. -/
theorem scalarPropagatorJump_tendsto (g : ℝ →ᵇ ℝ) (pole : ℝ) :
    Tendsto (fun ε : ℝ => ∫ x : ℝ, scalarPropagatorJump (x - pole) ε * (g x : ℂ))
      (𝓝[>] 0) (𝓝 ((↑(-2 * Real.pi * g pole) : ℂ) * Complex.I)) := by
  sorry

end Coelestis.QuantumFieldTheory
