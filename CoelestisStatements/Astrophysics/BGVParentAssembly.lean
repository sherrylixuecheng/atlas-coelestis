import BGV.General
set_option autoImplicit false
namespace Coelestis.Astrophysics
/-! Human reference: Borde, Guth and Vilenkin, Phys. Rev. Lett. 90 (2003),
238301, https://arxiv.org/abs/gr-qc/0110012. -/
theorem bgv_parent_null_incomplete_avg : _ := by
  exact BGV.bgv_null_incomplete_avg
theorem bgv_parent_timelike_incomplete_avg : _ := by
  exact BGV.bgv_timelike_incomplete_avg
end Coelestis.Astrophysics
