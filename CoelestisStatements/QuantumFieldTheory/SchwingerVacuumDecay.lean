import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Constant-field spinor vacuum decay from the mode formula (QF-131)

In natural units, assume the constant-field mode occupation
`exp (-π (m² + pₓ² + pᵧ²) / b)`, where `b = |qE| > 0` and `m > 0`.
The transverse logarithmic moment of order `n` is weighted by the spin
multiplicity and longitudinal level flux, together `2b/(2π)³` in the
momentum integral. Two Gaussian integrals evaluate each moment. The
logarithmic series converges pointwise, and a summable bound on the integrated
absolute moments justifies interchanging the series and integral.

The supplied mode and phase-space formulas are the continuum inputs of
Cohen and McGady (arXiv:0807.1117), Sec. III, equations (20)–(21).
Deriving them from the Dirac field and identifying the rate with the imaginary
part of the one-loop effective action remain in QF-25.
-/

open MeasureTheory

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false

/-- Supplied spinor mean occupation for a transverse momentum mode. -/
noncomputable def schwingerModeOccupation (b m px py : ℝ) : ℝ :=
  Real.exp (-Real.pi * (m ^ 2 + px ^ 2 + py ^ 2) / b)

/-- Integrating the n-th logarithmic moment over transverse momenta yields the n-th
term of Schwinger's vacuum-decay series, including the spin and phase-space factor. -/
theorem schwinger_transverse_moment (b m : ℝ) (n : ℕ) (hb : 0 < b) (hn : 0 < n) :
    (2 * b / (2 * Real.pi) ^ 3) *
      (∫ p : ℝ × ℝ, schwingerModeOccupation b m p.1 p.2 ^ n / (n : ℝ)) =
    b ^ 2 / (4 * Real.pi ^ 3) *
      (Real.exp (-(n : ℝ) * Real.pi * m ^ 2 / b) / (n : ℝ) ^ 2) := by
  sorry

/-- Integrating the logarithm of the supplied no-pair mode probability gives the
full constant-field spinor vacuum-decay series under the supplied normalization. -/
theorem schwinger_vacuum_decay_series (b m : ℝ) (hb : 0 < b) (hm : 0 < m) :
    (2 * b / (2 * Real.pi) ^ 3) *
      (∫ p : ℝ × ℝ, -Real.log (1 - schwingerModeOccupation b m p.1 p.2)) =
    b ^ 2 / (4 * Real.pi ^ 3) * ∑' n : ℕ,
      Real.exp (-(n + 1 : ℝ) * Real.pi * m ^ 2 / b) / (n + 1 : ℝ) ^ 2 := by
  sorry

end Coelestis.QuantumFieldTheory
