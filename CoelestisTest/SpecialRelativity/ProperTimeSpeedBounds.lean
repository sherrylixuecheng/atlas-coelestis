import Coelestis.SpecialRelativity.ProperTimeSpeedBounds

set_option autoImplicit false

namespace Coelestis.SpecialRelativity

open Set Lightlike

-- A spatially stationary clock measures the coordinate time.
example : properTime (fun t : ℝ => fun _ : Fin 1 => t) 0 4 = 4 := by
  rw [proper_time_constant_speed (speedSq := 0) _ (by norm_num)]
  · norm_num
  · fun_prop
  · intro t _
    have h : HasDerivAt (fun t : ℝ => fun _ : Fin 1 => t) (fun _ => 1) t :=
      hasDerivAt_pi.mpr (fun _ => hasDerivAt_id t)
    rw [h.deriv]
  · intro t _
    simp [spatialSq]

end Coelestis.SpecialRelativity
