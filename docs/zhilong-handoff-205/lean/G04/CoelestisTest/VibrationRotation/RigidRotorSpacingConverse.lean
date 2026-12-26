import Coelestis.VibrationRotation.RigidRotorSpacingConverse

/-! VR-05 tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
namespace Coelestis.VibrationRotation

open ChemPaperLib.SpectroscopyAndPhotochemistry

/-- Non-vacuity: the rigid rotor with `B = 3` satisfies the three spectral conditions. -/
example : RotationalSpectrum.energy 3 ((0 : ℕ) : ℝ) = 0 :=
  (rigid_rotor_levels_iff (E := fun J : ℕ => RotationalSpectrum.energy 3 J) (B := 3)).mpr
    (fun _ => rfl) |>.1

/-- Known answer: the level `J = 2` with `B = 3` has energy `18`. -/
example : RotationalSpectrum.energy 3 2 = 18 := by
  norm_num [RotationalSpectrum.energy]

end Coelestis.VibrationRotation
