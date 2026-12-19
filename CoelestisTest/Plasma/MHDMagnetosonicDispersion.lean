import Coelestis.Plasma.MHDMagnetosonicDispersion

set_option autoImplicit false
namespace CoelestisTest.Plasma
open Coelestis.Plasma Matrix
open scoped Matrix

-- For perpendicular propagation the compressive stiffness is P + B²/μ.
example :
    uniformMHDModeStiffness 1 1 ![2, 0, 0] ![0, 0, 1] ![0, 0, 1] =
      (5 : ℝ) • (![0, 0, 1] : Fin 3 → ℝ) := by
  rw [mhd_magnetosonic_stiffness_block]
  funext i
  fin_cases i <;> norm_num [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

example :
    (5 : ℝ) ^ 2 - 1 ^ 2 * (1 + (2 ^ 2 + 0 ^ 2) / 1) * 5 +
      1 ^ 4 * 1 * (0 ^ 2 / 1) = 0 := by
  apply mhd_magnetosonic_mode_dispersion 1 1 2 0 1 5 0 1
  · rw [mhd_magnetosonic_stiffness_block]
    funext i
    fin_cases i <;> norm_num [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · exact Or.inr one_ne_zero

end CoelestisTest.Plasma
