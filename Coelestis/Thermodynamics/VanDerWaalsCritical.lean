import Coelestis.Thermodynamics.VanDerWaalsMaxwell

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

private lemma vdw_hasDerivAt (a b RT v : ℝ) (hb : b < v) (hv : v ≠ 0) :
    HasDerivAt (maxwellVdwPressure a b RT) (-RT / (v - b) ^ 2 + 2 * a / v ^ 3) v := by
  have hvb : v - b ≠ 0 := sub_ne_zero.mpr hb.ne'
  have h1 := (hasDerivAt_const v RT).div ((hasDerivAt_id v).sub_const b) hvb
  have h2 := (hasDerivAt_const v a).div ((hasDerivAt_id v).pow 2) (pow_ne_zero 2 hv)
  convert h1.sub h2 using 1
  · funext w; simp [maxwellVdwPressure]
  · simp only [id, Pi.pow_apply]
    field_simp
    ring

private lemma vdw_deriv1_hasDerivAt (a b RT v : ℝ) (hb : b < v) (hv : v ≠ 0) :
    HasDerivAt (fun w => -RT / (w - b) ^ 2 + 2 * a / w ^ 3)
      (2 * RT / (v - b) ^ 3 - 6 * a / v ^ 4) v := by
  have hvb : v - b ≠ 0 := sub_ne_zero.mpr hb.ne'
  have h1 := (hasDerivAt_const v (-RT)).div (((hasDerivAt_id v).sub_const b).pow 2)
    (pow_ne_zero 2 hvb)
  have h2 := (hasDerivAt_const v (2 * a)).div ((hasDerivAt_id v).pow 3) (pow_ne_zero 3 hv)
  convert h1.add h2 using 1
  · funext w; simp only [Pi.add_apply, Pi.div_apply, Pi.pow_apply, id]
  · simp only [Pi.pow_apply, id]
    field_simp
    ring

private lemma vdw_deriv_eq (a b RT v : ℝ) (hB : 0 < b) (hb : b < v) :
    deriv (maxwellVdwPressure a b RT) v = -RT / (v - b) ^ 2 + 2 * a / v ^ 3 ∧
      deriv (deriv (maxwellVdwPressure a b RT)) v = 2 * RT / (v - b) ^ 3 - 6 * a / v ^ 4 := by
  have hv : v ≠ 0 := (hB.trans hb).ne'
  refine ⟨(vdw_hasDerivAt a b RT v hb hv).deriv, ?_⟩
  have hev : deriv (maxwellVdwPressure a b RT) =ᶠ[𝓝 v]
      fun w => -RT / (w - b) ^ 2 + 2 * a / w ^ 3 := by
    filter_upwards [Ioi_mem_nhds hb] with w hw
    exact (vdw_hasDerivAt a b RT w hw (hB.trans hw).ne').deriv
  rw [hev.deriv_eq]
  exact (vdw_deriv1_hasDerivAt a b RT v hb hv).deriv

/-- **Critical point.** For `a, b, R > 0` and `v > b`, the isotherm at temperature `T` has
`∂p/∂v = ∂²p/∂v² = 0` at `v` if and only if `v = 3b` and `T = 8a/(27Rb)`. -/
theorem vdw_critical_point_iff {a b R T v : ℝ} (hA : 0 < a) (hB : 0 < b) (hR : 0 < R)
    (hV : b < v) :
    (deriv (maxwellVdwPressure a b (R * T)) v = 0 ∧
        deriv (deriv (maxwellVdwPressure a b (R * T))) v = 0) ↔
      (v = vdwCriticalVolume b ∧ T = vdwCriticalTemperature a b R) := by
  obtain ⟨h1, h2⟩ := vdw_deriv_eq a b (R * T) v hB hV
  rw [h1, h2]
  have hv : 0 < v := hB.trans hV
  have hvb : 0 < v - b := sub_pos.mpr hV
  unfold vdwCriticalVolume vdwCriticalTemperature
  constructor
  · rintro ⟨e1, e2⟩
    have f1 : R * T * v ^ 3 = 2 * a * (v - b) ^ 2 := by
      field_simp at e1; linarith
    have f2 : R * T * v ^ 4 = 3 * a * (v - b) ^ 3 := by
      field_simp at e2; linarith
    have hprod : a * (v - b) ^ 2 * (3 * b - v) = 0 := by
      have : R * T * v ^ 4 = 2 * a * (v - b) ^ 2 * v := by rw [← f1]; ring
      nlinarith [this, f2]
    have hvc : v = 3 * b := by
      rcases mul_eq_zero.mp hprod with h | h
      · exfalso; have : 0 < a * (v - b) ^ 2 := by positivity
        linarith
      · linarith
    refine ⟨hvc, ?_⟩
    subst hvc
    have h27 : R * T * (27 * b ^ 3) = 2 * a * (4 * b ^ 2) := by
      have := f1; ring_nf at this ⊢; linarith
    have hz : (R * T * (27 * b) - 8 * a) * b ^ 2 = 0 := by linear_combination h27
    have hb2 : b ^ 2 ≠ 0 := by positivity
    have hRT : R * T * (27 * b) = 8 * a := by
      have := (mul_eq_zero.mp hz).resolve_right hb2; linarith
    field_simp
    linarith
  · rintro ⟨rfl, rfl⟩
    constructor <;> · field_simp; ring_nf

/-- **Critical pressure.** `p(v_c, T_c) = a/(27b²)`. -/
theorem vdw_critical_pressure {a b R : ℝ} (hB : 0 < b) (hR : 0 < R) :
    maxwellVdwPressure a b (R * vdwCriticalTemperature a b R) (vdwCriticalVolume b) =
      vdwCriticalPressure a b := by
  unfold maxwellVdwPressure vdwCriticalTemperature vdwCriticalVolume vdwCriticalPressure
  have hb : b ≠ 0 := hB.ne'
  have hr : R ≠ 0 := hR.ne'
  field_simp
  ring

/-- **Law of corresponding states.** With `p_r = p/p_c`, `v_r = v/v_c`, `T_r = T/T_c`,
`(p_r + 3/v_r²)(3 v_r − 1) = 8 T_r` for every `v > b`. -/
theorem vdw_reduced_equation {a b R T v : ℝ} (hA : 0 < a) (hB : 0 < b) (hR : 0 < R)
    (hV : b < v) :
    (maxwellVdwPressure a b (R * T) v / vdwCriticalPressure a b +
        3 / (v / vdwCriticalVolume b) ^ 2) * (3 * (v / vdwCriticalVolume b) - 1) =
      8 * (T / vdwCriticalTemperature a b R) := by
  unfold maxwellVdwPressure vdwCriticalPressure vdwCriticalVolume vdwCriticalTemperature
  have hv : v ≠ 0 := (hB.trans hV).ne'
  have hvb : v - b ≠ 0 := sub_ne_zero.mpr hV.ne'
  have ha : a ≠ 0 := hA.ne'
  have hb : b ≠ 0 := hB.ne'
  have hr : R ≠ 0 := hR.ne'
  have h3 : 3 * (v / (3 * b)) - 1 = (v - b) / b := by field_simp
  rw [h3]
  field_simp
  ring

end Coelestis.Thermodynamics
