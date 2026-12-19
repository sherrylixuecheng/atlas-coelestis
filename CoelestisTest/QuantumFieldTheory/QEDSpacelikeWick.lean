import Coelestis.QuantumFieldTheory.QEDSpacelikeWick

set_option autoImplicit false

open Complex

namespace Coelestis.QuantumFieldTheory

example :
    (∫ t : ℝ, qedTwoPropagatorEnergy 8 1 2 1 t) =
      I * (∫ t : ℝ, qedTwoPropagatorEnergy 8 1 2 1 (t * I)) :=
  (qed_two_propagator_wick 8 1 2 1 (by norm_num)).2.2

example : qedTwoPropagatorEnergy 6 1 2 0 0 = 3 := by
  simp [qedTwoPropagatorEnergy, qedFeynmanEnergyDenominator, show (6 : ℂ) / (2 : ℂ) = 3 by norm_num]

example : (1 : ℝ) / 1 ^ 2 - 2 / (1 + 1) ^ 2 + 1 / (1 + 2 * 1) ^ 2 = 11 / 18 := by
  rw [qed_pv_squared_propagator_cancellation (by norm_num) (by norm_num)]
  norm_num

end Coelestis.QuantumFieldTheory
