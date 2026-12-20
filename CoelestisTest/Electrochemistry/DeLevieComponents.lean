import Coelestis.Electrochemistry.DeLevieComponents

/-! # de Levie closed-pore impedance component checks

Unit line constants (`R = c = L = 1`) satisfy every hypothesis of the component limits.
At `ω = 2` the propagation constant is exactly `1 + i`, whose square is `2i = R · iωc`. -/

set_option autoImplicit false

namespace CoelestisTest.Electrochemistry

open Coelestis.Electrochemistry Filter Topology

/-- Known answer: `ωRc/2 = 1` gives `q = 1 + i`. -/
private theorem deLeviePropagation_unit : deLeviePropagation 1 1 2 = 1 + Complex.I := by
  norm_num [deLeviePropagation]

/-- Known answer: `(1 + i)² = 2i`, independently of `deLeviePropagation_sq`. -/
example : deLeviePropagation 1 1 2 ^ 2 = 2 * Complex.I := by
  rw [deLeviePropagation_unit]
  linear_combination Complex.I_sq

/-- The general identity `q² = R (iωc)` at the same point. -/
example : deLeviePropagation 1 1 2 ^ 2 = ((1 : ℝ) : ℂ) * (Complex.I * ((2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) :=
  deLeviePropagation_sq one_pos one_pos two_pos

/-- Non-vacuity: unit constants satisfy all hypotheses of the low-frequency limits. -/
example : Tendsto (fun ω => (deLevieImpedance 1 1 1 ω).re) (𝓝[>] 0) (𝓝 (1 * 1 / 3)) :=
  deLevieImpedance_re_tendsto_low one_pos one_pos one_pos

example : Tendsto (fun ω => ω * (deLevieImpedance 1 1 1 ω).im) (𝓝[>] 0) (𝓝 (-1 / (1 * 1))) :=
  deLevieImpedance_im_tendsto_low one_pos one_pos one_pos

/-- Non-vacuity: the high-frequency limits at unit constants. -/
example : Tendsto (fun ω => (deLevieImpedance 1 1 1 ω).im / √(1 / (2 * ω * 1))) atTop
    (𝓝 (-1)) :=
  deLevieImpedance_im_tendsto_high one_pos one_pos one_pos

end CoelestisTest.Electrochemistry
