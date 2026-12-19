import Coelestis.AMOPhysics.SisyphusOpticalBlochReduction

/-! AM-24 · A driven resonant channel and its saturated transfer rate. -/
set_option autoImplicit false
namespace Coelestis.AMOPhysics

example : SisyphusChannelSteady 2 0 1 1 0 (2 / 3) (1 / 6) := by
  norm_num [SisyphusChannelSteady]

example : (2 / 3 : ℝ) * 2 * (1 / 6) = 2 * 1 * (1 / 2) / (3 * (1 + 1 / 2)) := by
  have h : SisyphusChannelSteady 2 0 1 1 0 (2 / 3) (1 / 6) := by
    norm_num [SisyphusChannelSteady]
  exact (sisyphus_weak_channel_pumping 2 0 1 1 0 (2 / 3) (1 / 6) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h).1

end Coelestis.AMOPhysics
