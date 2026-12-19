import Coelestis.Plasma.WoltjerPeriodicModeInverse

/-! # PL-12 · A transverse mode and its vector potential -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma Matrix

private def wavevector : Fin 3 → ℝ := ![0, 0, 2]
private def cosineAmplitude : Fin 3 → ℝ := ![1, 0, 0]
private def sineAmplitude : Fin 3 → ℝ := ![0, 1, 0]

example :
    (wavevector ⬝ᵥ wavevector) ≠ 0 ∧
      wavevector ⬝ᵥ cosineAmplitude = 0 ∧ wavevector ⬝ᵥ sineAmplitude = 0 := by
  norm_num [wavevector, cosineAmplitude, sineAmplitude, vec3_dotProduct]

example :
    woltjerModePotential wavevector (cosineAmplitude, sineAmplitude) =
      (![(-1 : ℝ) / 2, 0, 0], ![0, (-1 : ℝ) / 2, 0]) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    norm_num [woltjerModePotential, wavevector, cosineAmplitude, sineAmplitude,
      cross_apply, vec3_dotProduct, Pi.smul_apply, smul_eq_mul]

end CoelestisTest.Plasma
