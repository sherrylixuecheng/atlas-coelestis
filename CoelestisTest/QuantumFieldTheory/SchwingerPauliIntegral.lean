import Coelestis.QuantumFieldTheory.SchwingerPauliIntegral

open Coelestis.QuantumFieldTheory

set_option autoImplicit false

-- The inner slice at pole mass 2 and photon parameter 1/2 has value 1/2.
example :
    (∫ _ in (0 : ℝ)..(1 - 1 / 2),
      (2 : ℝ) ^ 2 * ((1 - 1 / 2) * (1 / 2)) / ((1 - 1 / 2) ^ 2 * 2 ^ 2)) = 1 / 2 := by
  norm_num [intervalIntegral.integral_const, smul_eq_mul]

-- A positive pole mass and nonzero normalization give a nonzero integral.
example : schwingerPauliParameterIntegral Real.pi 2 = 1 / 2 := by
  rw [schwinger_pauli_parameter_integral _ _ (by norm_num)]
  field_simp [Real.pi_ne_zero]
