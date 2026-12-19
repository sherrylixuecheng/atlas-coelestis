import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# TH-25 · Maxwell construction for a van der Waals isotherm

The pressure law at fixed temperature uses the product RT, attraction a and
excluded volume b. For candidate liquid and gas volumes above b > 0, the
pressure derivative of the Helmholtz energy is integrated along the isotherm.
If the endpoints have the same pressure, a vanishing signed area is equivalent
to a line tangent to the energy at both endpoints. Existence of such endpoints,
the global supporting-line condition and stability are separate questions.
-/

open MeasureTheory Set

namespace Coelestis.Thermodynamics

/-- Molar pressure along the van der Waals isotherm. -/
noncomputable def maxwellVdwPressure (a b RT v : ℝ) : ℝ :=
  RT / (v - b) - a / v ^ 2

/-- Helmholtz energy primitive, up to a temperature-dependent additive constant. -/
noncomputable def maxwellVdwEnergy (a b RT v : ℝ) : ℝ :=
  -RT * Real.log (v - b) - a / v

/-- Endpoint pressures and a vanishing signed area characterize a common tangent. -/
theorem vdw_equal_area_iff_common_tangent {a b RT vl vg p : ℝ}
    (hb : 0 < b) (hl : b < vl) (hlg : vl < vg)
    (hLiquid : maxwellVdwPressure a b RT vl = p)
    (hGas : maxwellVdwPressure a b RT vg = p) :
    (∫ v in vl..vg, (maxwellVdwPressure a b RT v - p)) = 0 ↔
      ∃ c : ℝ, ∀ v ∈ ({vl, vg} : Set ℝ),
        maxwellVdwEnergy a b RT v = c - p * v ∧
          HasDerivAt (maxwellVdwEnergy a b RT) (-p) v := by
  sorry

end Coelestis.Thermodynamics
