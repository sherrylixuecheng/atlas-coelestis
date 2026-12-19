import Coelestis.Plasma.VlasovCoulombKernelMoment

/-! # A unit velocity ball and a zero phase-space slice. -/
set_option autoImplicit false
namespace Coelestis.Plasma

open MeasureTheory Metric

example : (∫ v : VlasovVelocity3 in ball 0 1, (‖v‖ ^ 2)⁻¹) = 4 * Real.pi := by
  simpa using (vlasov_coulomb_kernel_ball 1 (by norm_num)).2

example : (∫ _ : VlasovVelocity3, (0 : ℝ)) = 0 := by simp

end Coelestis.Plasma
