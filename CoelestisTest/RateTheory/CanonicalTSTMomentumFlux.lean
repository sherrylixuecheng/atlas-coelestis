import Coelestis.RateTheory.CanonicalTSTMomentumFlux

/-! # Forward-momentum flux checks

At `β = 1/2`, `h = 4` the flux per unit partition ratio is `1/(βh) = 1/2` whatever the mass,
and with `Q‡/Q_R = 2` it doubles; a partition ratio fixed by `ΔH‡ = −RT ln 2`, `ΔS‡ = 0`
satisfies the quasi-equilibrium hypothesis, so the Eyring corollary applies to it. -/
namespace CoelestisTest.RateTheory

open Coelestis.RateTheory

/-- Known answer: `β = 1/2`, `h = 4`, `m = 3`, unit partition ratio. -/
example : canonicalTSTMomentumFlux (1 / 2) 4 3 1 1 = 1 / 2 := by
  rw [canonicalTSTMomentumFlux_eq (by norm_num) (by norm_num)]
  norm_num

/-- The flux does not depend on the reaction-coordinate mass. -/
example : canonicalTSTMomentumFlux (1 / 2) 4 1 2 1 = canonicalTSTMomentumFlux (1 / 2) 4 7 2 1 := by
  rw [canonicalTSTMomentumFlux_eq (by norm_num) (by norm_num),
    canonicalTSTMomentumFlux_eq (by norm_num) (by norm_num)]

/-- Non-vacuity of the Eyring corollary with a nontrivial partition ratio `2`:
`k_B = 1`, `T = 2`, `h = 4`, `m = 3`, `R = 1`, `ΔH‡ = −2 ln 2`, `ΔS‡ = 0`. -/
example : canonicalTSTMomentumFlux (1 / (1 * 2)) 4 3 2 1 =
    Stoodfast.Chemistry.eyringRate 1 4 1 2 (-(1 * 2) * Real.log 2) 0 := by
  refine canonicalTSTMomentumFlux_eq_eyringRate (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  have hArg : -(-(1 * 2) * Real.log 2 - 2 * 0) / (1 * 2) = Real.log 2 := by ring
  rw [hArg, Real.exp_log (by norm_num)]
  norm_num

/-- Known answer of the Eyring value itself: the same data give `k_B T/h · 2 = 1`. -/
example : canonicalTSTMomentumFlux (1 / (1 * 2)) 4 3 2 1 = 1 := by
  rw [canonicalTSTMomentumFlux_eq (by norm_num) (by norm_num)]
  norm_num

end CoelestisTest.RateTheory
