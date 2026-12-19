import Coelestis.SolidElectronic.EffectiveMassTaylorWindow

open Coelestis.SolidElectronic

example :
    |envelopeDispersion (0 : ℝ) (iteratedDeriv 2 (fun x : ℝ => x ^ 3) 0) 1 - 1| ≤ 1 := by
  have h := effective_mass_taylor_cubic (fun x : ℝ => x ^ 3) 6 1 (by fun_prop)
    (by norm_num [deriv_pow])
    (by intro t ht; norm_num [iteratedDeriv_succ', deriv_pow])
  simpa using h
