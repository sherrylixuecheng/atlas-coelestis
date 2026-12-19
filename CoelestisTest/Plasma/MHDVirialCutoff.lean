import Coelestis.Plasma.MHDVirialCutoff

/-! The cutoff derivative is the identity at the origin and its test vanishes
on the outer boundary. -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma

example : fderiv ℝ (mhdVirialTest 1) 0 = ContinuousLinearMap.id ℝ (Fin 3 → ℝ) := by
  obtain ⟨C, _, h⟩ := mhd_virial_test_derivative_bounds
  exact (h 1 zero_lt_one 0).2 (by simp)

example : mhdVirialTest 1 (Pi.single (0 : Fin 3) (2 : ℝ)) = 0 := by
  apply mhd_virial_test_eq_zero 1 zero_lt_one
  norm_num [Pi.norm_single]

end CoelestisTest.Plasma
