import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Damping of the Lorentzian Volterra density depends on the initial width (PL-61)

Theory: PL-61 solves the density equation of a Lorentzian electron equilibrium when the initial
perturbation has the same velocity width as the equilibrium.
Setting: the same Volterra kernel with decay rate `2` and plasma frequency `1`, and initial free
streaming with decay rate `1` in place of `2`.
Proved: the explicit continuous solution of that equation, and that no constant multiple of
`exp (-2 t)` bounds it, so the PL-61 envelope needs the matching initial profile.
Proof sketch: explicit antiderivative of the memory integral.
Not covered: the kinetic equation behind the modified free-streaming term (paper proof only).
Catalogue id: PL-61. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open intervalIntegral

/-- Density for equilibrium rate `2`, initial rate `1`, unit frequency and unit amplitude. -/
noncomputable def mismatchedWidthDensity (t : ℝ) : ℝ :=
  Real.exp (-t) / 2 + Real.exp (-2 * t) * (Real.cos t + Real.sin t) / 2

/-- The density is continuous. -/
theorem mismatchedWidthDensity_continuous : Continuous mismatchedWidthDensity := by
  sorry

/-- Real memory integral of the density. -/
theorem mismatchedWidthDensity_memory (t : ℝ) :
    ∫ s in (0 : ℝ)..t, (t - s) * Real.exp (-2 * (t - s)) * mismatchedWidthDensity s =
      Real.exp (-t) - mismatchedWidthDensity t := by
  sorry

/-- No multiple of the equilibrium envelope `exp (-2 t)` bounds the density. -/
theorem mismatchedWidthDensity_not_enveloped (M : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ M * Real.exp (-2 * t) < mismatchedWidthDensity t := by
  sorry

/-- The PL-61 conclusion fails when the free-streaming term decays at a different rate from the
memory kernel: the density solves the Volterra equation, starts at one, and has no envelope
with the rate of the kernel. -/
theorem lorentzian_mismatched_width_counterexample :
    ∃ ρ : ℝ → ℂ, Continuous ρ ∧ ρ 0 = 1 ∧
      (∀ t : ℝ, 0 ≤ t → ρ t = ((Real.exp (-1 * t) : ℝ) : ℂ) * 1 +
        ∫ s in (0 : ℝ)..t, (-((1 : ℝ) : ℂ) ^ 2) * ((t - s : ℝ) : ℂ) *
          ((Real.exp (-2 * (t - s)) : ℝ) : ℂ) * ρ s) ∧
      ¬ ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ‖ρ t‖ ≤ M * Real.exp (-2 * t) := by
  sorry

end Coelestis.Plasma
