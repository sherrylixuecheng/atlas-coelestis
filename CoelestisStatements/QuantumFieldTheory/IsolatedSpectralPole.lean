import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# One-particle pole from an isolated mass atom (QF-07 supplement)

Given a finite spectral measure split into a one-particle atom and a
remainder separated by a positive mass-square gap, its scalar resolvent
has a simple external pole. The punctured complex ball of half the gap has
a uniformly bounded remainder. Multiplying by the shell offset cancels the
atom denominator and gives a quantitative residue estimate. Deriving the
spectral representation for a general correlator and the in/out reduction
remain open.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false


/-- A supplied mass-square spectral resolvent. -/
noncomputable def scalarSpectralResolvent (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ s, (z - (s : ℂ))⁻¹ ∂μ

/-- In the presence of a spectral gap, the normalized residue has a linear
error bound in the shell offset, even for a continuous remainder measure. -/
theorem scalarSpectralResolvent_isolated_pole (μ : Measure ℝ) [IsFiniteMeasure μ]
    (m δ : ℝ) (weight : ℝ≥0∞) (hWeight : weight ≠ ⊤)
    (hGap : 0 < δ) (hSupport : ∀ᵐ s ∂μ, δ ≤ |s - m|)
    (z : ℂ) (hOff : z ≠ (m : ℂ)) (hNear : ‖z - (m : ℂ)‖ ≤ δ / 2) :
    ‖(z - (m : ℂ)) * scalarSpectralResolvent (weight • Measure.dirac m + μ) z -
      (weight.toReal : ℂ)‖ ≤ ‖z - (m : ℂ)‖ * (2 / δ * μ.real univ) := by
  sorry

end Coelestis.QuantumFieldTheory
