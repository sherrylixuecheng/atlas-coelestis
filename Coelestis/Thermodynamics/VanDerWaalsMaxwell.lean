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
  have hderiv (v : ℝ) (hv : b < v) :
      HasDerivAt (maxwellVdwEnergy a b RT) (-maxwellVdwPressure a b RT v) v := by
    have hv0 : v ≠ 0 := (hb.trans hv).ne'
    have hd := ((Real.hasDerivAt_log (sub_pos.mpr hv).ne').comp v
      ((hasDerivAt_id v).sub_const b)).const_mul (-RT)
    have hinv := (hasDerivAt_const v a).div (hasDerivAt_id v) hv0
    convert hd.sub hinv using 1
    · rfl
    · simp [maxwellVdwPressure, div_eq_mul_inv]
      ring
  have hcont : ContinuousOn (fun v => maxwellVdwPressure a b RT v - p) (uIcc vl vg) := by
    rw [uIcc_of_le hlg.le]
    have hv (v : ℝ) (hv : v ∈ Icc vl vg) : b < v := hl.trans_le hv.1
    exact ((continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun v hv' => (sub_pos.mpr (hv v hv')).ne')).sub (continuousOn_const.div
      (continuousOn_id.pow 2) (fun v hv' => pow_ne_zero 2 (hb.trans (hv v hv')).ne'))).sub
      continuousOn_const
  have hIntegral : (∫ v in vl..vg, (maxwellVdwPressure a b RT v - p)) =
      (-maxwellVdwEnergy a b RT vg - p * vg) - (-maxwellVdwEnergy a b RT vl - p * vl) := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v hv => by
      rw [uIcc_of_le hlg.le] at hv
      simpa using ((hderiv v (hl.trans_le hv.1)).neg.sub ((hasDerivAt_id v).const_mul p)))
      (hcont.intervalIntegrable)
  rw [hIntegral]
  constructor
  · intro h
    refine ⟨maxwellVdwEnergy a b RT vl + p * vl, ?_⟩
    intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with hv | hv
    · rw [hv]
      exact ⟨by ring, by simpa [hLiquid] using hderiv vl hl⟩
    · rw [hv]
      exact ⟨by linarith, by simpa [hGas] using hderiv vg (hl.trans hlg)⟩
  · rintro ⟨c, hc⟩
    have hl' := (hc vl (by simp)).1
    have hg' := (hc vg (by simp)).1
    linarith

end Coelestis.Thermodynamics
