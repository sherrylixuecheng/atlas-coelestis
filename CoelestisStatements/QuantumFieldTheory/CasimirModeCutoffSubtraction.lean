import Mathlib

/-!
# QF-26 · Exponential mode cutoff and bulk subtraction for ideal parallel plates

For the separated ideal-conductor oscillator spectrum, positive normal indices
carry two polarizations and the zero index carries one. The frequency cutoff
is exponential. Integrating each radial transverse branch gives the weight
below, with the zero-point energy prefactor in plateRegulatedEnergy. Subtract
the continuum integral at the same cutoff, then remove the cutoff. The result
is the attractive electromagnetic coefficient. The construction here begins
with the separated oscillator spectrum and does not construct a Fock
quantization of the unbounded Maxwell operator.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace Coelestis.QuantumFieldTheory

/-- The dimensionless transverse branch after frequency integration. -/
noncomputable def plateCutoffWeight (x s : ℝ) : ℝ :=
  Real.exp (-(x * s)) * ((x * s)^2 + 2 * (x * s) + 2)

/-- One polarization at zero instead of two subtracts half of the zero-index weight. -/
noncomputable def plateCutoffRelative (x : ℝ) : ℝ :=
  ((∑' n : ℕ, plateCutoffWeight x (n : ℝ)) - plateCutoffWeight x 0 / 2 -
    ∫ s in Ioi 0, plateCutoffWeight x s) / x^3

/-- For plate separation a, the normal-mode spacing is π/a. -/
noncomputable def plateRegulatedEnergy (ℏ c A a ε : ℝ) : ℝ :=
  ℏ * c * A * (Real.pi / a)^3 / (2 * Real.pi) *
    plateCutoffRelative (ε * (Real.pi / a))

theorem plate_cutoff_bulk (x : ℝ) (hx : 0 < x) :
    (∫ s in Ioi 0, plateCutoffWeight x s) = 6 / x := by
  sorry

theorem plate_cutoff_sum (x : ℝ) (hx : 0 < x) :
    let q := Real.exp (-x)
    (∑' n : ℕ, plateCutoffWeight x (n : ℝ)) =
      x^2 * (q * (1+q) / (1-q)^3) + 2*x * (q / (1-q)^2) + 2 * (1-q)⁻¹ := by
  sorry

theorem plate_cutoff_relative_limit :
    Tendsto plateCutoffRelative (𝓝[>] (0 : ℝ)) (𝓝 (-1/360)) := by
  sorry

theorem plate_electromagnetic_cutoff_limit (ℏ c A a : ℝ) (ha : 0 < a) :
    Tendsto (plateRegulatedEnergy ℏ c A a) (𝓝[>] (0 : ℝ))
      (𝓝 (-Real.pi^2 * ℏ * c * A / (720 * a^3))) := by
  sorry

end Coelestis.QuantumFieldTheory
