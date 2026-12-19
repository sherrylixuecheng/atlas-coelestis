import Coelestis.AMOPhysics.SisyphusCoolingBalance

/-! Known answers at weak saturation and at the Doppler threshold. -/

namespace Coelestis.AMOPhysics.Test

example :
    sisyphusFriction 1 1 8 1 (1 / 8) = 24 ∧
    sisyphusDiffusion 1 1 8 1 (1 / 8) = 6 := by
  norm_num [sisyphusFriction, sisyphusPumpingTime, sisyphusDiffusion,
    sisyphusPhase, Fin.sum_univ_succ]

example : sisyphusDiffusion 1 1 8 1 (1 / 8) / sisyphusFriction 1 1 8 1 (1 / 8) < 1 / 2 := by
  have h := (sisyphus_balance_below_doppler 1 1 8 1 (1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  simpa using h.mpr (by norm_num)

example :
    sisyphusDiffusion 1 1 8 1 (1 / 4) / sisyphusFriction 1 1 8 1 (1 / 4) = 1 / 2 := by
  rw [(sisyphus_balance_below_doppler 1 1 8 1 (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1]
  norm_num

end Coelestis.AMOPhysics.Test
