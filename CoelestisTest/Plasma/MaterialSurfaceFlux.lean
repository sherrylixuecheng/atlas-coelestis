import Coelestis.Plasma.MaterialSurfaceFlux

set_option autoImplicit false

namespace Coelestis.Plasma

/-- A stationary orthonormal flux frame has nonzero signed flux. -/
example : (materialFluxFrame ![1, 0, 0] ![0, 1, 0] ![0, 0, 1]).det = 1 := by
  norm_num [Matrix.det_fin_three, materialFluxFrame, Matrix.of_apply]

/-- The same frame witnesses the material derivative hypotheses with zero velocity gradient. -/
example (t : ℝ) :
    HasDerivAt (fun _ : ℝ => (materialFluxFrame ![1, 0, 0] ![0, 1, 0] ![0, 0, 1]).det)
      0 t := by
  refine hasDerivAt_materialFluxFrame_det
    (fun _ => ![1, 0, 0]) (fun _ => ![0, 1, 0]) (fun _ => ![0, 0, 1]) 0 t ?_ ?_ ?_
  · intro i
    simpa using hasDerivAt_const t ((![1, 0, 0] : Fin 3 → ℝ) i)
  · intro i
    simpa using hasDerivAt_const t ((![0, 1, 0] : Fin 3 → ℝ) i)
  · intro i
    simpa using hasDerivAt_const t ((![0, 0, 1] : Fin 3 → ℝ) i)

end Coelestis.Plasma
