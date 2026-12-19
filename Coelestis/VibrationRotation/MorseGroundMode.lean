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
  let logSlope := fun x : ℝ => -(depth - 1 / 2) + depth * Real.exp (-x)
  have hExp (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hMode (x : ℝ) : HasDerivAt (morseGroundMode depth)
      (morseGroundMode depth x * logSlope x) x := by
    have hinner := ((hasDerivAt_id x).const_mul (-(depth - 1 / 2))).sub ((hExp x).const_mul depth)
    convert hinner.exp using 1
    · rfl
    · simp [morseGroundMode, logSlope]
  have hSlope (x : ℝ) : HasDerivAt logSlope (-(depth * Real.exp (-x))) x := by
    simpa [logSlope] using ((hExp x).const_mul depth).const_add (-(depth - 1 / 2))
  refine ⟨?_, fun x => ⟨Real.exp_pos _, ?_⟩⟩
  · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hDepth.ne')]
  have hFirst : deriv (morseGroundMode depth) = fun y => morseGroundMode depth y * logSlope y :=
    funext fun y => (hMode y).deriv
  rw [hFirst]
  change -(deriv (morseGroundMode depth * logSlope) x) +
    morsePotential depth x * morseGroundMode depth x = (depth - 1 / 4) * morseGroundMode depth x
  rw [((hMode x).mul (hSlope x)).deriv]
  unfold logSlope morsePotential
  ring

end Coelestis.VibrationRotation
