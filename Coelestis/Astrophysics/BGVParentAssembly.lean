import BGV.General
set_option autoImplicit false
namespace Coelestis.Astrophysics
/-! Human reference: Borde, Guth and Vilenkin, Phys. Rev. Lett. 90 (2003),
238301, https://arxiv.org/abs/gr-qc/0110012. The imported BGV kernel gives
the null and noncomoving-timelike averaged-expansion incompleteness bounds in
a real normed coordinate model. Lorentzian manifold packaging remains outside
this assembly. -/
theorem bgv_parent_null_incomplete_avg : _ := by
  exact BGV.bgv_null_incomplete_avg
theorem bgv_parent_timelike_incomplete_avg : _ := by
  exact BGV.bgv_timelike_incomplete_avg
end Coelestis.Astrophysics
