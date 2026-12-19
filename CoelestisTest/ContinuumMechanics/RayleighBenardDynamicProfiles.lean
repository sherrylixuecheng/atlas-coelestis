import Coelestis.ContinuumMechanics.RayleighBenardDynamicProfiles

/-! FL-20 · Applying the vertical operator to a purely imaginary constant. -/

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics

open Coelestis.ContinuumMechanics

example (z : ℝ) : rayleighComplexVertical 2 (fun _ => Complex.I) z = -4 * Complex.I := by
  apply Complex.ext <;>
    norm_num [rayleighComplexVertical, rayleighBenardVertical, Complex.mul_re, Complex.mul_im]

end CoelestisTest.ContinuumMechanics
