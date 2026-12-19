import Coelestis.QuantumFieldTheory.LatticeWardEndpoint

/-! Known-answer checks for `LatticeWardEndpoint`. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Complex

example :
    wardPathAmplitude (wardGaugeHop (fun _ _ : Fin 2 => (3 : ℂ))
      (fun k => (k.val : ℝ)) 7) 0 0 [1, 0, 1] = 81 := by
  rw [ward_path_gauge_covariance]
  norm_num [wardPathAmplitude]

end Coelestis.QuantumFieldTheory
