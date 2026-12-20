import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

/-!
# Phase-space area and action-angle variables of the harmonic oscillator (CM-16 extension)

Theory: for the one-dimensional harmonic oscillator `H(q, p) = p²/(2m) + mω²q²/2`, the
region of phase space below energy `E > 0` is the interior of an ellipse of area
`2πE/ω`. The action variable `J = (area)/(2π) = (1/2π)∮ p dq` therefore equals `E/ω`, the
Hamiltonian is `H = ωJ`, and the angle `θ` conjugate to `J` has Poisson bracket
`{θ, J} = 1`.

Setting and assumptions: phase plane `ℝ × ℝ` with points `(q, p)` and Lebesgue measure
(the product of the Lebesgue measures on the two axes); mass `m > 0` and angular
frequency `ω > 0` (only `m ω ≠ 0` for the bracket); energy `E > 0` for the area.
The action is the function `J(q, p) = (p²/(mω) + mωq²)/2`. The angle is
`θ(q, p) = arctan(-p/(mωq))`, the branch of the CM-41 chart angle
(`q ∝ cos θ`, `p ∝ -sin θ`) on the half-planes `q ≠ 0`; the bracket is evaluated there.

Version: the strict region `{H < E}` is used, so the area is computed with
`volume_regionBetween_eq_integral` (the closed region has the same area, not stated here).
The bracket is the coordinate Poisson bracket
`∂θ/∂q ∂J/∂p - ∂θ/∂p ∂J/∂q`. The inverse statement, unit Jacobian of the chart
`(θ, J) ↦ (q, p)` and the orbit integral `∮ p dq = 2πJ`, is CM-41.

Proof sketch: `H < E` iff `|p| < √(2mE - m²ω²q²)`, which forces `|q| < a = √(2E/(mω²))`,
so the region lies between the graphs `±√(2mE - m²ω²q²)` over `[-a, a]`. The area
integral `2√(2mE) ∫_{-a}^{a} √(1 - (q/a)²) dq` is `2√(2mE) · aπ/2 = 2πE/ω` by
`integral_sqrt_one_sub_sq`. The bracket is a direct derivative computation.

Not covered: the closed region and the energy shell itself (measure zero), the global
angle on the whole punctured plane (branch at `q = 0`), the canonical chart and orbit
integral (CM-41), and anharmonic oscillators.
Catalogue id: CM-16 (new local extension; parent unchanged). Written by Claude Opus 5.5
medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

/-- The phase-space region `{(q, p) : p²/(2m) + mω²q²/2 < E}` below energy `E`. -/
def harmonicEnergyRegion (m ω E : ℝ) : Set (ℝ × ℝ) :=
  {z | z.2 ^ 2 / (2 * m) + m * ω ^ 2 * z.1 ^ 2 / 2 < E}

/-- The action variable `J(q, p) = (p²/(mω) + mωq²)/2` of the harmonic oscillator. -/
noncomputable def harmonicAction (m ω q p : ℝ) : ℝ :=
  (p ^ 2 / (m * ω) + m * ω * q ^ 2) / 2

/-- The angle variable `θ(q, p) = arctan(-p/(mωq))`, on the half-planes `q ≠ 0`. -/
noncomputable def harmonicAngle (m ω q p : ℝ) : ℝ :=
  Real.arctan (-p / (m * ω * q))

/-- The Hamiltonian is the frequency times the action: `H(q, p) = ω J(q, p)`. -/
theorem harmonic_hamiltonian_eq_freq_mul_action {m ω : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0)
    (q p : ℝ) :
    p ^ 2 / (2 * m) + m * ω ^ 2 * q ^ 2 / 2 = ω * harmonicAction m ω q p := by
  sorry

/-- Area of the energy ellipse: the region `H < E` has Lebesgue measure `2πE/ω`. -/
theorem harmonic_energy_region_volume {m ω E : ℝ} (hm : 0 < m) (hω : 0 < ω) (hE : 0 < E) :
    MeasureTheory.volume (harmonicEnergyRegion m ω E)
      = ENNReal.ofReal (2 * Real.pi * E / ω) := by
  sorry

/-- Action from area: `J = (area of {H < E})/(2π) = E/ω`. -/
theorem harmonic_action_from_area {m ω E : ℝ} (hm : 0 < m) (hω : 0 < ω) (hE : 0 < E) :
    (MeasureTheory.volume (harmonicEnergyRegion m ω E)).toReal / (2 * Real.pi) = E / ω := by
  sorry

/-- On the energy shell through any phase point with positive energy, the action function
equals the enclosed phase-space area divided by `2π`. -/
theorem harmonic_action_eq_area_on_shell {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (q p : ℝ)
    (hE : 0 < p ^ 2 / (2 * m) + m * ω ^ 2 * q ^ 2 / 2) :
    harmonicAction m ω q p
      = (MeasureTheory.volume
          (harmonicEnergyRegion m ω (p ^ 2 / (2 * m) + m * ω ^ 2 * q ^ 2 / 2))).toReal
        / (2 * Real.pi) := by
  sorry

/-- Angle–action bracket: on `q ≠ 0`, `∂θ/∂q ∂J/∂p - ∂θ/∂p ∂J/∂q = 1`. -/
theorem harmonic_angle_action_bracket {m ω : ℝ} (hmω : m * ω ≠ 0) {q : ℝ} (hq : q ≠ 0)
    (p : ℝ) :
    deriv (fun q' => harmonicAngle m ω q' p) q * deriv (fun p' => harmonicAction m ω q p') p
      - deriv (fun p' => harmonicAngle m ω q p') p
        * deriv (fun q' => harmonicAction m ω q' p) q = 1 := by
  sorry

end Coelestis.ClassicalMechanics
