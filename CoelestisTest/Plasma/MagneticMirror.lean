import Coelestis.Plasma.MagneticMirror

/-! # Magnetic mirror loss-cone tests (PL-17) -/

namespace Coelestis.Plasma

example : 0 < mirrorParallelSq 4 1 4 0 := by
  apply ((mirror_loss_cone (s := 4) (B₀ := 1) (Bmax := 4) (θ := 0)
    (by norm_num) (by norm_num) (by norm_num)).1).2
  norm_num

example : mirrorParallelSq 4 1 1 (Real.pi / 2) = 0 := by
  apply ((mirror_loss_cone (s := 4) (B₀ := 1) (Bmax := 1) (θ := Real.pi / 2)
    (by norm_num) (by norm_num) (by norm_num)).2).2
  simp

end Coelestis.Plasma
