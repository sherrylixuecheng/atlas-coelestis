import Mathlib

/-!
# QD-11 · A logarithm obstruction at the half-turn in a triangular system

In an upper-triangular two-state generator with eigenvalues iθ and −iθ,
the upper off-diagonal variation of its exponential is its coupling
times the time integral of the relative phase. At θ = π this integral
vanishes, so no triangular logarithm with these fixed diagonal values
can produce a nonzero off-diagonal entry via that variation formula.
The variation formula is expressed as an explicit scalar integral.
Linking branch selection to the full Magnus convergence theorem is separate.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

/-- Relative-phase integral arising in the off-diagonal triangular propagation. -/
noncomputable def magnusRelativePhaseIntegral (θ : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, Complex.exp ((2 * (θ : ℂ) * Complex.I) * (t : ℂ))
/-- At a nonzero integral winding the relative-phase contribution vanishes. -/
theorem magnus_phase_resonance (k : ℤ) (hk : k ≠ 0) :
    magnusRelativePhaseIntegral ((k : ℝ) * Real.pi) = 0 := by
  sorry

/-- No finite triangular coupling yields the prescribed nonzero resonant entry. -/
theorem magnus_resonant_entry_obstruction (w : ℂ) (hw : w ≠ 0) :
    ¬ ∃ b : ℂ, b * magnusRelativePhaseIntegral Real.pi = w := by
  sorry

end Coelestis.QuantumDynamics
