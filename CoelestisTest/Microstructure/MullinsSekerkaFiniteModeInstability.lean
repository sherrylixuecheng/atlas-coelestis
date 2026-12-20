import Coelestis.Microstructure.MullinsSekerkaFiniteModeInstability

/-! MK-12 · Concrete finite-mode threshold checks for sectoral harmonics. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

example :
    0 < mullinsSekerkaModeGrowth 1 1 1 15 1 := by
  rw [mullinsSekerkaModeGrowth_factor 1 1 1 15 1 (by norm_num)]
  norm_num [mullinsSekerkaModeFactor]

example :
    0 < (let Y := mullinsSekerkaSectoral 1
      let G := mullinsSekerkaBaseGradient 1 1 15
      let A := -(mullinsSekerkaAngularLaplace Y 0 0 + 2 * Y 0 0) / 15 ^ 2 - G
      let F := mullinsSekerkaSeparatedMode 1 15 Y
      1 * (-2 * G / 15 + deriv (fun r => A * F r 0 0) 15)) := by
  apply (mullinsSekerka_finite_mode_instability 1 (by norm_num) 1 1 15 1
    (by norm_num) (by norm_num) (by norm_num)).mpr
  norm_num [mullinsSekerkaModeFactor]

example : ¬ ((2 : ℝ) * mullinsSekerkaModeFactor 2 / 1 < 10) := by
  norm_num [mullinsSekerkaModeFactor]

end Coelestis.Microstructure
