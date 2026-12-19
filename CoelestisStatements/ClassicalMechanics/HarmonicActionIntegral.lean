import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The physical harmonic-oscillator action (CM-41)

Scale canonical position and momentum reciprocally by the square root of mω.
The Jacobian in ordered coordinates (θ, J) is one, so the physical phase-area
element agrees with the action-angle element. The normalized cycle integral of
p dq gives J and the physical Hamiltonian evaluated on the cycle is ωJ.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

/-- Position on a positive-action oscillator orbit, in physical coordinates. -/
noncomputable def harmonicActionPosition (m ω J θ : ℝ) : ℝ :=
  Real.sqrt (2 * J) / Real.sqrt (m * ω) * Real.cos θ

/-- Momentum on the same orbit, with the angle increasing in Hamiltonian time. -/
noncomputable def harmonicActionMomentum (m ω J θ : ℝ) : ℝ :=
  -(Real.sqrt (2 * J) * Real.sqrt (m * ω) * Real.sin θ)

/-- The physical oscillator action-angle map has canonical Jacobian in the order (θ, J). -/
theorem harmonic_action_angle_jacobian (m ω J θ : ℝ)
    (hmω : 0 < m * ω) (hJ : 0 < J) :
    deriv (harmonicActionPosition m ω J) θ *
        deriv (fun j => harmonicActionMomentum m ω j θ) J -
      deriv (fun j => harmonicActionPosition m ω j θ) J *
        deriv (harmonicActionMomentum m ω J) θ = 1 := by
  sorry

/-- Integrating physical p dq over one orbit gives 2πJ and the orbit energy is ωJ. -/
theorem harmonic_action_integral_and_energy (m ω J θ : ℝ)
    (hm : 0 < m) (hω : 0 < ω) (hJ : 0 ≤ J) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      harmonicActionMomentum m ω J φ * deriv (harmonicActionPosition m ω J) φ) /
        (2 * Real.pi) = J ∧
      harmonicActionMomentum m ω J θ ^ 2 / (2 * m) +
        (m * ω ^ 2 / 2) * harmonicActionPosition m ω J θ ^ 2 = ω * J := by
  sorry

end Coelestis.ClassicalMechanics
