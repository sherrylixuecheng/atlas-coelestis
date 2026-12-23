import Mathlib

/-!
# QF-32 · Normal-threshold jump of the scalar equal-mass bubble

Use the Feynman-parameter representation of the scalar bubble, with the
overall loop normalization removed. For timelike s > 4m² the two logarithm
prescriptions differ by 2πi precisely between the two threshold roots.
The regulated jump is uniformly bounded, so integrating gives the
equal-mass phase-space factor sqrt(1−4m²/s). The Lorentzian loop integral
reduction to this Feynman-parameter representation and general cuts
remain separate.
-/

set_option autoImplicit false

open Complex MeasureTheory Filter Set
open scoped ComplexConjugate Topology

namespace Coelestis.QuantumFieldTheory

/-- Invariant scalar Feynman denominator after the equal-mass bubble is combined. -/
def scalarBubbleDenominator (m s x : ℝ) : ℝ := m^2 - s * x * (1 - x)

/-- Positive symmetric regulator decreasing to zero. -/
noncomputable def scalarBubbleRegulator (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- Upper-minus-lower boundary prescription for the complex logarithm. -/
noncomputable def scalarBubbleLogJump (y : ℝ) (n : ℕ) : ℂ :=
  Complex.log ⟨y, scalarBubbleRegulator n⟩ - Complex.log ⟨y, -scalarBubbleRegulator n⟩

/-- The real parts cancel exactly at finite regulator. -/
theorem scalar_bubble_logJump_phase (y : ℝ) (n : ℕ) :
    scalarBubbleLogJump y n =
      (↑(2 * Complex.arg ⟨y, scalarBubbleRegulator n⟩) : ℂ) * I := by
  sorry

/-- Pointwise boundary jump away from a Feynman-parameter threshold root. -/
theorem scalar_bubble_logJump_pointwise (y : ℝ) (hy : y ≠ 0) :
    Tendsto (scalarBubbleLogJump y) atTop (𝓝 (if y < 0 then (2 * Real.pi : ℂ) * I else 0)) := by
  sorry

/-- The integrated regulated log jump tends to the equal-mass two-body cut above threshold. -/
theorem scalar_bubble_normal_cut (m s : ℝ) (hm : 0 < m) (hs : 4 * m^2 < s) :
    Tendsto (fun n : ℕ => ∫ x in Icc (0 : ℝ) 1,
      scalarBubbleLogJump (scalarBubbleDenominator m s x) n) atTop
      (𝓝 (((2 * Real.pi * Real.sqrt (1 - 4 * m^2 / s) : ℝ) : ℂ) * I)) := by
  sorry

theorem scalarBubbleRegulator_pos (n : ℕ) : 0 < scalarBubbleRegulator n := by
  sorry

end Coelestis.QuantumFieldTheory
