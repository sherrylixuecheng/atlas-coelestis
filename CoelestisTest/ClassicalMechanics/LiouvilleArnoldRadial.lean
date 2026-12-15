import Coelestis.ClassicalMechanics.LiouvilleArnoldRadial

/-! A nonzero one-mode witness and the unit oscillator's quarter-turn (CM-10). -/

namespace Coelestis.ClassicalMechanics

example :
    ∃! angle : Fin 1 → Real.Angle, ∀ i, radialToPhase (1 / 2) (angle i) = (1, 0) := by
  apply (radial_jointLevel_unique_angles (fun _ => 1 / 2) (by intro i; norm_num)
    (fun _ => (1, 0))).mp
  intro i
  norm_num [radialAction]

example :
    radialToPhase (1 / 2) (↑(Real.pi / 2) : Real.Angle) = (0, -1) := by
  norm_num [radialToPhase, Real.Angle.cos_coe, Real.Angle.sin_coe]

example : HasDerivAt (fun I : ℝ => I ^ 2) 2 1 := by
  simpa using HasDerivAt.fun_pow (hasDerivAt_id (1 : ℝ)) 2

end Coelestis.ClassicalMechanics
