import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# VR-16 · Positive Morse ground-mode solution

In the dimensionless coordinate x, the Morse potential is λ²(1 − exp(−x))²
and the kinetic operator is −d²/dx². For λ > 1/2 the candidate ground-mode
profile is exp(−(λ − 1/2)x − λ exp(−x)). Differentiating twice verifies its
eigenvalue λ − 1/4 and its positivity. The spectral assertion that this is
the lowest eigenvalue of a self-adjoint operator requires a separate argument.
-/

namespace Coelestis.VibrationRotation

/-- Dimensionless Morse potential with its minimum at zero. -/
noncomputable def morsePotential (depth x : ℝ) : ℝ :=
  depth ^ 2 * (1 - Real.exp (-x)) ^ 2

/-- Positive, unnormalized candidate ground-mode profile. -/
noncomputable def morseGroundMode (depth x : ℝ) : ℝ :=
  Real.exp (-(depth - 1 / 2) * x - depth * Real.exp (-x))

/-- The profile solves the Morse equation with an energy below the dissociation threshold. -/
theorem morse_ground_mode_equation {depth : ℝ} (hDepth : 1 / 2 < depth) :
    depth - 1 / 4 < depth ^ 2 ∧
      ∀ x : ℝ, 0 < morseGroundMode depth x ∧
        -(deriv (deriv (morseGroundMode depth)) x) +
          morsePotential depth x * morseGroundMode depth x =
          (depth - 1 / 4) * morseGroundMode depth x := by
  sorry

end Coelestis.VibrationRotation
