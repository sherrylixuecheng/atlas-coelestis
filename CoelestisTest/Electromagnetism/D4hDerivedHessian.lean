import Coelestis.Electromagnetism.D4hDerivedHessian

/-!
# Tests for the derived Hessian of the D4h RF potential (EL-43 extension)

1. **Non-vacuity.** The site hypotheses of the benchmarks hold: `x = y = √(8/95)` for Cross-5
   and `s = 2/5`, `z = √(1/5)` for Octa-7.
2. **Known answers.** `Φ(1, 0, 0) = 1 + 3a` at `a = 1`, `b = 0`; the derived mixed entry
   `∂_y ∂_x Φ` at `(1, 1, 0)` with `a = b = 0` is `−24`; the centre determinant at `b = 1` is `16`.
-/

namespace Coelestis.Electromagnetism.Test

open Coelestis.Electromagnetism

/-- Test 1a: a concrete Cross-5 diagonal site. -/
example : IsNondegenerateCriticalSite (-1 / 16) (-2 / 5) (Real.sqrt (8 / 95)) (Real.sqrt (8 / 95)) 0 :=
  cross5_derived_sites.2 _ _ (Real.sq_sqrt (by norm_num)) (Real.sq_sqrt (by norm_num))

/-- Test 1b: the Octa-7 equatorial spoke at `s = 2/5` on both axes. -/
example :
    IsNondegenerateCriticalSite (-1 / 8) (1 / 5) (2 / 5) 0 0 ∧
      IsNondegenerateCriticalSite (-1 / 8) (1 / 5) 0 (2 / 5) 0 :=
  octa7_derived_sites.2.2 (2 / 5) (by norm_num)

/-- Test 1c: the Octa-7 axial site at `z = √(1/5)`. -/
example : IsNondegenerateCriticalSite (-1 / 8) (1 / 5) 0 0 (Real.sqrt (1 / 5)) :=
  octa7_derived_sites.2.1 _ (Real.sq_sqrt (by norm_num))

/-- Test 2a: a value of the potential. -/
example : d4hPotential 1 0 1 0 0 = 4 := by
  norm_num [d4hPotential]

/-- Test 2b: a derived mixed second derivative. -/
example : d4hHessian 0 0 1 1 0 0 1 = -24 := by
  first
    | norm_num [d4hHessian_eq]
    | (rw [d4hHessian_eq]; norm_num)

/-- Test 2c: the centre determinant `16 b³` at `b = 1`. -/
example : (d4hHessian 3 1 0 0 0).det = 16 := by
  norm_num [hub_derived_det]

end Coelestis.Electromagnetism.Test
