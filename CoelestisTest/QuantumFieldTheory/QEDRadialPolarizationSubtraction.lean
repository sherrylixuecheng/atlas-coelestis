import Coelestis.QuantumFieldTheory.QEDRadialPolarizationSubtraction

/-! QF-13 · The finite cutoff has a nonzero logarithmic and rational term. -/
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

example : qedRadialPolarization 1 1 = Real.log 2 - 1 / 2 := by
  rw [qed_radial_polarization_eval zero_lt_one zero_le_one]
  simp only [one_add_one_eq_two, Real.log_one, sub_zero]
  ring

end Coelestis.QuantumFieldTheory
