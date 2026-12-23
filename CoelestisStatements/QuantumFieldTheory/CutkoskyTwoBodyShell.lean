import Mathlib

/-!
# QF-32 · Positive-energy two-particle cut in the center-of-mass frame

Select positive energies on both propagator shells. The on-shell equations
fix the two energies and the radial momentum squared. Such shells exist
exactly at and above the mass-sum threshold for strictly positive masses
and positive external energy. The radial derivative gives the cut
Jacobian away from threshold. Interpretation as a loop discontinuity
requires the separate contour and distributional arguments.
-/

set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

/-- Two positive-energy shells with opposite spatial momenta of length `k`. -/
def cutkoskyTwoBodyShell (m₁ m₂ E k e₁ e₂ : ℝ) : Prop :=
  0 ≤ k ∧ 0 < e₁ ∧ 0 < e₂ ∧ e₁ + e₂ = E ∧
    e₁ ^ 2 = k ^ 2 + m₁ ^ 2 ∧ e₂ ^ 2 = k ^ 2 + m₂ ^ 2

/-- The simultaneous physical shells give the radial Källén factor. -/
theorem cutkosky_two_body_kallen (m₁ m₂ E k e₁ e₂ : ℝ)
    (h : cutkoskyTwoBodyShell m₁ m₂ E k e₁ e₂) :
    2 * E * e₁ = E ^ 2 + m₁ ^ 2 - m₂ ^ 2 ∧
    2 * E * e₂ = E ^ 2 + m₂ ^ 2 - m₁ ^ 2 ∧
    4 * E ^ 2 * k ^ 2 =
      (E ^ 2 - (m₁ + m₂) ^ 2) * (E ^ 2 - (m₁ - m₂) ^ 2) := by
  sorry

/-- Positive-energy selection excludes the pseudothreshold branch. -/
theorem cutkosky_two_body_threshold (m₁ m₂ E : ℝ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (∃ k e₁ e₂ : ℝ, cutkoskyTwoBodyShell m₁ m₂ E k e₁ e₂) ↔ m₁ + m₂ ≤ E := by
  sorry

/-- Radial derivative of the energy-sum constraint off threshold. -/
theorem cutkosky_two_body_radial_derivative (m₁ m₂ E k e₁ e₂ : ℝ)
    (h : cutkoskyTwoBodyShell m₁ m₂ E k e₁ e₂) :
    HasDerivAt (fun r : ℝ => Real.sqrt (r ^ 2 + m₁ ^ 2) +
      Real.sqrt (r ^ 2 + m₂ ^ 2) - E) (k * E / (e₁ * e₂)) k := by
  sorry

end Coelestis.QuantumFieldTheory
