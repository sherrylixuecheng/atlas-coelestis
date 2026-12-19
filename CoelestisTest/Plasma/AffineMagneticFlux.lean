import Coelestis.Plasma.AffineMagneticFlux

/-! Doubling all three spatial lengths preserves the flux of the transported unit frame. -/

set_option autoImplicit false

namespace Coelestis.Plasma

private noncomputable def dilation : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • 1

example : dilation.det = 8 := by
  norm_num [dilation, Matrix.det_smul]

example : (affineFluxFrame dilation 1).det = 1 := by
  rw [affineFluxFrame_det]
  · simp
  · norm_num [dilation, Matrix.det_smul]

end Coelestis.Plasma
