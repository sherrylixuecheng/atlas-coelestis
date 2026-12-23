import CoelestisStatements.QuantumFieldTheory.CutkoskyTwoBodyShell
import CoelestisStatements.QuantumFieldTheory.ScalarBubbleCut

/-!
# QF-32 · Equality of the equal-mass bubble jump and the two-body phase space

In the center-of-mass frame the two positive-energy factors give 1/(4e₁e₂).
The radial volume contributes k² and on-shell reduction divides by the
absolute energy-sum derivative. Angular integration uses the solid-angle
coordinates dφ dz with z = cos θ. With the conventional factor (2π)⁻²,
the integrated two-body phase space is β/(8π), where β = √(1−4m²/E²).
The supplied Feynman-parameter bubble jump is i(4π)² times this phase space.
The reduction of the original Lorentzian loop integral to that representation
is a separate step.
-/

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology
namespace Coelestis.QuantumFieldTheory

/-- Center-of-mass cut mass after the positive-energy constraints and the
one-dimensional on-shell delta reduction. `g` is the radial derivative. -/
noncomputable def twoBodyCutAngularIntegral (k e₁ e₂ g : ℝ) : ℝ :=
  ∫ z in Icc (-1 : ℝ) 1, ∫ φ in Icc (0 : ℝ) (2 * Real.pi),
    k ^ 2 / ((2 * Real.pi) ^ 2 * (4 * e₁ * e₂) * |g|)

/-- For a positive radial shell the Jacobian integrates to k/(4πE). -/
theorem two_body_cut_angular_integral (m₁ m₂ E k e₁ e₂ : ℝ)
    (h : cutkoskyTwoBodyShell m₁ m₂ E k e₁ e₂) (hk : 0 < k) :
    let g := deriv (fun r : ℝ => Real.sqrt (r ^ 2 + m₁ ^ 2) +
      Real.sqrt (r ^ 2 + m₂ ^ 2) - E) k
    twoBodyCutAngularIntegral k e₁ e₂ g = k / (4 * Real.pi * E) := by
  sorry

/-- At an equal-mass physical shell above threshold, the jump of the supplied
scalar bubble representation equals the angularly integrated shell cut. -/
theorem scalar_bubble_jump_eq_two_body_cut (m E k e₁ e₂ : ℝ)
    (hm : 0 < m) (hE : 2 * m < E) (h : cutkoskyTwoBodyShell m m E k e₁ e₂) :
    let g := deriv (fun r : ℝ => Real.sqrt (r ^ 2 + m ^ 2) +
      Real.sqrt (r ^ 2 + m ^ 2) - E) k
    Tendsto (fun n : ℕ => ∫ x in Icc (0 : ℝ) 1,
      scalarBubbleLogJump (scalarBubbleDenominator m (E ^ 2) x) n) atTop
      (𝓝 ((((4 * Real.pi) ^ 2 * twoBodyCutAngularIntegral k e₁ e₂ g : ℝ) : ℂ) *
        Complex.I)) := by
  sorry

end Coelestis.QuantumFieldTheory
