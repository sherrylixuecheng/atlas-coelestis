import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Harmonic forcing and the displacement resonance (CM-40)

For the scalar oscillator with mass m, damping γ, and stiffness k, a sinusoidal force
has a sinusoidal particular solution. Solving for the cosine and sine coefficients
gives a squared amplitude with denominator (k − mω²)² + (γω)². Completing the square
in ω² places the displacement resonance below the natural frequency when damping
is positive and weak enough. No claim about the time-domain transients is needed.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

/-- The real sinusoidal particular solution satisfies the damped driven equation. -/
theorem driven_damped_oscillator_ode
    (m γ k F ω : ℝ) (hγ : 0 < γ) (hω : 0 < ω) :
    let detuning := k - m * ω ^ 2
    let damping := γ * ω
    let denom := detuning ^ 2 + damping ^ 2
    let a := F * detuning / denom
    let b := F * damping / denom
    let x := fun t => a * Real.cos (ω * t) + b * Real.sin (ω * t)
    ∀ t, m * deriv (deriv x) t + γ * deriv x t + k * x t = F * Real.cos (ω * t) := by
  sorry

/-- The squared Euclidean norm of the two quadrature coefficients is the squared amplitude. -/
theorem driven_damped_oscillator_amplitude_sq
    (m γ k F ω : ℝ) (hγ : 0 < γ) (hω : 0 < ω) :
    let d := k - m * ω ^ 2
    let q := γ * ω
    let Q := d ^ 2 + q ^ 2
    (F * d / Q) ^ 2 + (F * q / Q) ^ 2 = F ^ 2 / Q := by
  sorry

/-- Under weak damping, the positive displacement resonance maximizes squared amplitude. -/
theorem driven_damped_oscillator_displacement_resonance
    (m γ k F : ℝ) (hm : 0 < m) (hγ : 0 < γ) (hWeak : γ ^ 2 < 2 * m * k) :
    let ωPeak := Real.sqrt (k / m - γ ^ 2 / (2 * m ^ 2))
    let ampSq := fun ω : ℝ => F ^ 2 / ((k - m * ω ^ 2) ^ 2 + (γ * ω) ^ 2)
    0 < ωPeak ∧ ∀ ω > 0, ampSq ω ≤ ampSq ωPeak := by
  sorry

end Coelestis.ClassicalMechanics
