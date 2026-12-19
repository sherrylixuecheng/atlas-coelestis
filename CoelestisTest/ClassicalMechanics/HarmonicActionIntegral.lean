import Coelestis.ClassicalMechanics.HarmonicActionIntegral

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

example :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      harmonicActionMomentum 2 3 4 φ * deriv (harmonicActionPosition 2 3 4) φ) /
      (2 * Real.pi) = 4 :=
  (harmonic_action_integral_and_energy 2 3 4 0 (by norm_num) (by norm_num) (by norm_num)).1

example : harmonicActionPosition 2 3 4 (Real.pi / 2) = 0 := by
  simp [harmonicActionPosition]

end Coelestis.ClassicalMechanics
