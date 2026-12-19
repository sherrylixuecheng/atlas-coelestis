import CoelestisStatements.Thermodynamics.VanDerWaalsMaxwell

/-!
# Critical point of the van der Waals fluid (TH-11 extension)

**Theory.** Along an isotherm the van der Waals pressure is `p(v) = RT/(v − b) − a/v²`
(`maxwellVdwPressure a b (R T)` of TH-25). The critical point is where the isotherm has a
horizontal inflection, `∂p/∂v = ∂²p/∂v² = 0`. In the physical region `v > b` this happens at
exactly one volume–temperature pair, `v_c = 3b`, `T_c = 8a/(27Rb)`, with pressure
`p_c = a/(27b²)`. In reduced variables `p_r = p/p_c`, `v_r = v/v_c`, `T_r = T/T_c` the equation
of state becomes the parameter-free law of corresponding states
`(p_r + 3/v_r²)(3 v_r − 1) = 8 T_r`.

**Setting and assumptions.** Molar volume `v`, gas constant `R`, attraction `a` and covolume `b`
with `0 < a`, `0 < b`, `0 < R` (hypotheses `hA`, `hB`, `hR`), and `b < v` (`hV`). The temperature
`T` is an arbitrary real; the conclusion forces `T = T_c > 0`. Derivatives are Mathlib `deriv`
in `v` at fixed `T`.

**Version.** Classical van der Waals equation, one mole, critical point characterized by the two
derivative conditions (not by the merging of the Maxwell coexistence volumes).

**Not covered.** The identification of `(v_c, T_c)` with the endpoint of the TH-25 coexistence
curve, critical exponents, and stability (`∂p/∂v < 0`) away from the critical point.

**Proof sketch.** `p' = −RT/(v−b)² + 2a/v³`, `p'' = 2RT/(v−b)³ − 6a/v⁴`. Clearing denominators,
`RT v³ = 2a(v−b)²` and `RT v⁴ = 3a(v−b)³`, so `a(v−b)²(3b − v) = 0`, i.e. `v = 3b`, and then
`RT = 8a/(27b)`.

Catalogue: extension of TH-11 (builds on TH-25's pressure definition). Written by Claude Opus 5.5
medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.Thermodynamics

/-- Critical molar volume `v_c = 3b`. -/
def vdwCriticalVolume (b : ℝ) : ℝ := 3 * b

/-- Critical temperature `T_c = 8a/(27Rb)`. -/
noncomputable def vdwCriticalTemperature (a b R : ℝ) : ℝ := 8 * a / (27 * R * b)

/-- Critical pressure `p_c = a/(27b²)`. -/
noncomputable def vdwCriticalPressure (a b : ℝ) : ℝ := a / (27 * b ^ 2)

/-- **Critical point.** For `a, b, R > 0` and `v > b`, the isotherm at temperature `T` has
`∂p/∂v = ∂²p/∂v² = 0` at `v` if and only if `v = 3b` and `T = 8a/(27Rb)`. -/
theorem vdw_critical_point_iff {a b R T v : ℝ} (hA : 0 < a) (hB : 0 < b) (hR : 0 < R)
    (hV : b < v) :
    (deriv (maxwellVdwPressure a b (R * T)) v = 0 ∧
        deriv (deriv (maxwellVdwPressure a b (R * T))) v = 0) ↔
      (v = vdwCriticalVolume b ∧ T = vdwCriticalTemperature a b R) := by
  sorry

/-- **Critical pressure.** `p(v_c, T_c) = a/(27b²)`. -/
theorem vdw_critical_pressure {a b R : ℝ} (hB : 0 < b) (hR : 0 < R) :
    maxwellVdwPressure a b (R * vdwCriticalTemperature a b R) (vdwCriticalVolume b) =
      vdwCriticalPressure a b := by
  sorry

/-- **Law of corresponding states.** With `p_r = p/p_c`, `v_r = v/v_c`, `T_r = T/T_c`,
`(p_r + 3/v_r²)(3 v_r − 1) = 8 T_r` for every `v > b`. -/
theorem vdw_reduced_equation {a b R T v : ℝ} (hA : 0 < a) (hB : 0 < b) (hR : 0 < R)
    (hV : b < v) :
    (maxwellVdwPressure a b (R * T) v / vdwCriticalPressure a b +
        3 / (v / vdwCriticalVolume b) ^ 2) * (3 * (v / vdwCriticalVolume b) - 1) =
      8 * (T / vdwCriticalTemperature a b R) := by
  sorry

end Coelestis.Thermodynamics
