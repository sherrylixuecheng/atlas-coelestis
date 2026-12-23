import Coelestis.Thermodynamics.VanDerWaalsMaxwell
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Uniqueness and stability of van der Waals coexistence volumes (TH-11 extension)

**Theory.** Along a van der Waals isotherm `p(v) = RT/(v − b) − a/v²` (`maxwellVdwPressure`
of TH-25) a *Maxwell coexistence pair* is a liquid volume `v_l` and a gas volume `v_g > v_l`
with the same pressure `p` and zero signed area `∫_{v_l}^{v_g} (p(v) − p) dv = 0`
(`IsVdwMaxwellPair`). By TH-25 this is the common tangent of the molar Helmholtz energy
`F(v) = −RT log(v − b) − a/v` (`maxwellVdwEnergy`). This file proves, for `b, RT > 0`:

* there is a third (unstable) root `v_l < w < v_g` of `p(v) = p` (`vdw_maxwell_middle_root`);
* the coexistence pressure is positive (`vdw_maxwell_pressure_pos`);
* both coexisting phases are mechanically stable, `∂p/∂v < 0` at `v_l` and at `v_g`
  (`vdw_maxwell_mechanically_stable`);
* the common tangent is a global supporting line: `F(v) ≥ F(v_l) + p v_l − p v` for every
  `v > b`, with equality only at `v_l` and `v_g` (`vdw_maxwell_supporting_line`), so the
  two-phase state minimizes the Helmholtz energy at fixed total volume (thermodynamic stability);
* at a given temperature there is at most one Maxwell pair (`vdw_maxwell_pair_unique`);
* no Maxwell pair exists when `8a ≤ 27 b RT`, i.e. at or above the critical temperature
  `T_c = 8a/(27Rb)` of TH-42 (`vdw_no_maxwell_pair_of_supercritical`).

**Setting and assumptions.** One mole of a classical van der Waals fluid at a fixed temperature,
entering only through the product `RT`; `0 < b` (`hB`), `0 < RT` (`hRT`), and `0 < a` (`hA`)
where it is used. Volumes satisfy `b < v_l < v_g` as part of `IsVdwMaxwellPair`.

**Version.** Classical equal-area (Maxwell) construction on the molar van der Waals isotherm;
stability means `∂p/∂v < 0` at the coexisting volumes and the global supporting-line property
of the molar Helmholtz energy.

**Not covered.** *Existence* of a Maxwell pair for every `0 < T < T_c` is not proved here: the
standard argument (the signed area as a continuous, strictly monotone function of the pressure
between the spinodal pressures) is left open, so the catalogue gap "existence" remains.
Also not covered: the shape of the coexistence curve, its approach to the critical point, and
metastability of the spinodal branches.

**Proof sketch.** Rolle on `F(v) + p v` gives the middle root `w`. Clearing denominators,
`p(v) = p` is the cubic `p v³ − (pb + RT) v² + a v − ab = 0` with roots `v_l, w, v_g`; Vieta's
relations give `p (v_l + w + v_g − b) = RT`, hence `p > 0`, and the factorization
`(p − p(v)) v² (v − b) = p (v − v_l)(v − w)(v − v_g)`, which gives the sign of the slope of
`F(v) + p v` on each interval and of `∂p/∂v` at the outer roots. For uniqueness, two different
pairs are separated by the supporting-line inequalities; Rolle then gives four distinct zeros
of the cubic numerator `−RT v³ + 2a (v − b)²` of `∂p/∂v`, which is impossible. Above `T_c` that
numerator vanishes at most at `v = 3b`, so the two Rolle zeros of a pair cannot both exist.

Catalogue: extension of TH-11 (builds on TH-25). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.Thermodynamics

/-- `(v_l, v_g, p)` is a Maxwell coexistence pair on the van der Waals isotherm: `b < v_l < v_g`,
both volumes have pressure `p`, and the signed equal-area integral vanishes. -/
def IsVdwMaxwellPair (a b RT vl vg p : ℝ) : Prop :=
  b < vl ∧ vl < vg ∧ maxwellVdwPressure a b RT vl = p ∧ maxwellVdwPressure a b RT vg = p ∧
    (∫ v in vl..vg, (maxwellVdwPressure a b RT v - p)) = 0

private lemma pressure_hasDerivAt {a b RT v : ℝ} (hB : 0 < b) (hbv : b < v) :
    HasDerivAt (maxwellVdwPressure a b RT) (-RT / (v - b) ^ 2 + 2 * a / v ^ 3) v := by
  have hv : v ≠ 0 := (hB.trans hbv).ne'
  have hvb : v - b ≠ 0 := sub_ne_zero.mpr hbv.ne'
  have h1 := (hasDerivAt_const v RT).div ((hasDerivAt_id v).sub_const b) hvb
  have h2 := (hasDerivAt_const v a).div ((hasDerivAt_id v).pow 2) (pow_ne_zero 2 hv)
  convert h1.sub h2 using 1
  · funext w; simp [maxwellVdwPressure]
  · simp only [id, Pi.pow_apply]
    field_simp
    ring

/-- The van der Waals Helmholtz energy has derivative `-p(v)` for `v > b`. -/
lemma maxwellVdwEnergy_hasDerivAt {a b RT v : ℝ} (hB : 0 < b) (hbv : b < v) :
    HasDerivAt (maxwellVdwEnergy a b RT) (-maxwellVdwPressure a b RT v) v := by
  have hv0 : v ≠ 0 := (hB.trans hbv).ne'
  have hd := ((Real.hasDerivAt_log (sub_pos.mpr hbv).ne').comp v
    ((hasDerivAt_id v).sub_const b)).const_mul (-RT)
  have hinv := (hasDerivAt_const v a).div (hasDerivAt_id v) hv0
  convert hd.sub hinv using 1
  · rfl
  · simp [maxwellVdwPressure, div_eq_mul_inv]
    ring

/-- Slope of `F(v) + p v`, the Helmholtz energy minus the common tangent line. -/
private lemma gibbs_hasDerivAt {a b RT p v : ℝ} (hB : 0 < b) (hbv : b < v) :
    HasDerivAt (fun y => maxwellVdwEnergy a b RT y + p * y)
      (p - maxwellVdwPressure a b RT v) v :=
  ((maxwellVdwEnergy_hasDerivAt (a := a) (RT := RT) hB hbv).add
    ((hasDerivAt_id' v).const_mul p)).congr_deriv (by ring)

/-- `p(v) = p` cleared of denominators. -/
private lemma cubic_of_pressure {a b RT v p : ℝ} (hB : 0 < b) (hbv : b < v)
    (hP : maxwellVdwPressure a b RT v = p) :
    p * v ^ 3 - (p * b + RT) * v ^ 2 + a * v - a * b = 0 := by
  have hvb : v - b ≠ 0 := sub_ne_zero.mpr hbv.ne'
  have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 (hB.trans hbv).ne'
  have e1 : RT / (v - b) * (v - b) = RT := div_mul_cancel₀ RT hvb
  have e2 : a / v ^ 2 * v ^ 2 = a := div_mul_cancel₀ a hv2
  unfold maxwellVdwPressure at hP
  linear_combination (-(v ^ 2 * (v - b))) * hP + v ^ 2 * e1 - (v - b) * e2

/-- `(p − p(v)) v² (v − b)` is the cubic of `cubic_of_pressure`. -/
private lemma slope_identity {a b RT p x : ℝ} (hB : 0 < b) (hbx : b < x) :
    (p - maxwellVdwPressure a b RT x) * (x ^ 2 * (x - b)) =
      p * x ^ 3 - (p * b + RT) * x ^ 2 + a * x - a * b := by
  have hxb : x - b ≠ 0 := sub_ne_zero.mpr hbx.ne'
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 (hB.trans hbx).ne'
  have e1 : RT / (x - b) * (x - b) = RT := div_mul_cancel₀ RT hxb
  have e2 : a / x ^ 2 * x ^ 2 = a := div_mul_cancel₀ a hx2
  unfold maxwellVdwPressure
  linear_combination (-x ^ 2) * e1 + (x - b) * e2

/-- A zero of `∂p/∂v` is a root of the cubic numerator `−RT x³ + 2a (x − b)²`. -/
private lemma crit_of_deriv_zero {a b RT x : ℝ} (hB : 0 < b) (hbx : b < x)
    (h0 : -RT / (x - b) ^ 2 + 2 * a / x ^ 3 = 0) :
    -RT * x ^ 3 + 2 * a * (x - b) ^ 2 = 0 := by
  have e1 : -RT / (x - b) ^ 2 * (x - b) ^ 2 = -RT :=
    div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hbx.ne'))
  have e2 : 2 * a / x ^ 3 * x ^ 3 = 2 * a := div_mul_cancel₀ _ (pow_ne_zero 3 (hB.trans hbx).ne')
  linear_combination ((x - b) ^ 2 * x ^ 3) * h0 - x ^ 3 * e1 - (x - b) ^ 2 * e2

private lemma neg_of_mul_eq {x y r : ℝ} (hy : 0 < y) (h : x * y = r) (hr : r < 0) : x < 0 := by
  by_contra hx
  push_neg at hx
  have := mul_nonneg hx hy.le
  linarith

private lemma pos_of_mul_eq {x y r : ℝ} (hy : 0 < y) (h : x * y = r) (hr : 0 < r) : 0 < x := by
  by_contra hx
  push_neg at hx
  have := mul_nonpos_of_nonpos_of_nonneg hx hy.le
  linarith

/-- A negative cubic numerator gives a negative slope `∂p/∂v`. -/
private lemma vdw_slope_neg {a b RT x : ℝ} (hB : 0 < b) (hbx : b < x)
    (hN : -RT * x ^ 3 + 2 * a * (x - b) ^ 2 < 0) :
    -RT / (x - b) ^ 2 + 2 * a / x ^ 3 < 0 := by
  have e1 : -RT / (x - b) ^ 2 * (x - b) ^ 2 = -RT :=
    div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hbx.ne'))
  have e2 : 2 * a / x ^ 3 * x ^ 3 = 2 * a := div_mul_cancel₀ _ (pow_ne_zero 3 (hB.trans hbx).ne')
  have hY : 0 < (x - b) ^ 2 * x ^ 3 :=
    mul_pos (pow_pos (sub_pos.mpr hbx) 2) (pow_pos (hB.trans hbx) 3)
  have hid : (-RT / (x - b) ^ 2 + 2 * a / x ^ 3) * ((x - b) ^ 2 * x ^ 3) =
      -RT * x ^ 3 + 2 * a * (x - b) ^ 2 := by
    linear_combination x ^ 3 * e1 + (x - b) ^ 2 * e2
  exact neg_of_mul_eq hY hid hN

/-- Vieta's first two relations for a cubic with three distinct roots. -/
private lemma cubic_vieta {c3 c2 c1 c0 r1 r2 r3 : ℝ} (h12 : r1 ≠ r2) (h13 : r1 ≠ r3)
    (h23 : r2 ≠ r3) (h1 : c3 * r1 ^ 3 + c2 * r1 ^ 2 + c1 * r1 + c0 = 0)
    (h2 : c3 * r2 ^ 3 + c2 * r2 ^ 2 + c1 * r2 + c0 = 0)
    (h3 : c3 * r3 ^ 3 + c2 * r3 ^ 2 + c1 * r3 + c0 = 0) :
    c3 * (r1 + r2 + r3) + c2 = 0 ∧ c3 * (r1 * r2 + r1 * r3 + r2 * r3) = c1 := by
  have e12 : c3 * (r1 ^ 2 + r1 * r2 + r2 ^ 2) + c2 * (r1 + r2) + c1 = 0 := by
    have h : (r1 - r2) * (c3 * (r1 ^ 2 + r1 * r2 + r2 ^ 2) + c2 * (r1 + r2) + c1) = 0 := by
      linear_combination h1 - h2
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h12)
  have e13 : c3 * (r1 ^ 2 + r1 * r3 + r3 ^ 2) + c2 * (r1 + r3) + c1 = 0 := by
    have h : (r1 - r3) * (c3 * (r1 ^ 2 + r1 * r3 + r3 ^ 2) + c2 * (r1 + r3) + c1) = 0 := by
      linear_combination h1 - h3
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h13)
  have s1 : c3 * (r1 + r2 + r3) + c2 = 0 := by
    have h : (r2 - r3) * (c3 * (r1 + r2 + r3) + c2) = 0 := by
      linear_combination e12 - e13
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h23)
  exact ⟨s1, by linear_combination -e12 + (r1 + r2) * s1⟩

/-- A cubic with four distinct roots has zero leading coefficient. -/
private lemma cubic_four_roots {c3 c2 c1 c0 x1 x2 x3 x4 : ℝ} (h12 : x1 < x2) (h23 : x2 < x3)
    (h34 : x3 < x4) (h1 : c3 * x1 ^ 3 + c2 * x1 ^ 2 + c1 * x1 + c0 = 0)
    (h2 : c3 * x2 ^ 3 + c2 * x2 ^ 2 + c1 * x2 + c0 = 0)
    (h3 : c3 * x3 ^ 3 + c2 * x3 ^ 2 + c1 * x3 + c0 = 0)
    (h4 : c3 * x4 ^ 3 + c2 * x4 ^ 2 + c1 * x4 + c0 = 0) : c3 = 0 := by
  obtain ⟨s123, -⟩ := cubic_vieta h12.ne (h12.trans h23).ne h23.ne h1 h2 h3
  obtain ⟨s124, -⟩ := cubic_vieta h12.ne (h12.trans (h23.trans h34)).ne
    (h23.trans h34).ne h1 h2 h4
  have h : (x3 - x4) * c3 = 0 := by linear_combination s123 - s124
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h34.ne)

/-- Rolle between two volumes of equal pressure gives a zero of the cubic numerator. -/
private lemma rolle_crit {a b RT x y q : ℝ} (hB : 0 < b) (hbx : b < x) (hxy : x < y)
    (hPx : maxwellVdwPressure a b RT x = q) (hPy : maxwellVdwPressure a b RT y = q) :
    ∃ z, x < z ∧ z < y ∧ -RT * z ^ 3 + 2 * a * (z - b) ^ 2 = 0 := by
  obtain ⟨z, hz, hz0⟩ := exists_hasDerivAt_eq_zero (f := maxwellVdwPressure a b RT)
    (f' := fun z => -RT / (z - b) ^ 2 + 2 * a / z ^ 3) hxy
    (fun z hz => (pressure_hasDerivAt (a := a) (RT := RT) hB
      (hbx.trans_le hz.1)).continuousAt.continuousWithinAt)
    (hPx.trans hPy.symm)
    (fun z hz => pressure_hasDerivAt (a := a) (RT := RT) hB (hbx.trans hz.1))
  exact ⟨z, hz.1, hz.2, crit_of_deriv_zero hB (hbx.trans hz.1) hz0⟩

/-- Equal area makes `F + p v` equal at the two coexisting volumes (TH-25). -/
private lemma gibbs_equal {a b RT vl vg p : ℝ} (hB : 0 < b)
    (hPair : IsVdwMaxwellPair a b RT vl vg p) :
    maxwellVdwEnergy a b RT vg + p * vg = maxwellVdwEnergy a b RT vl + p * vl := by
  obtain ⟨hl, hlg, hL, hG, hArea⟩ := hPair
  obtain ⟨c, hc⟩ := (vdw_equal_area_iff_common_tangent hB hl hlg hL hG).mp hArea
  have hcl := (hc vl (by simp)).1
  have hcg := (hc vg (by simp)).1
  linarith

private lemma anti_of_deriv {G G' : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hd : ∀ z ∈ Icc x y, HasDerivAt G (G' z) z) (hneg : ∀ z ∈ Ioo x y, G' z < 0) :
    G y < G x := by
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc x y)
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => by
      rw [interior_Icc] at hz
      rw [(hd z (Ioo_subset_Icc_self hz)).deriv]
      exact hneg z hz)
  exact hanti (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy

/-- A function with positive derivative on `(x, y)`, differentiable on `[x, y]`, increases. -/
lemma lt_of_hasDerivAt_pos_on {G G' : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hd : ∀ z ∈ Icc x y, HasDerivAt G (G' z) z) (hpos : ∀ z ∈ Ioo x y, 0 < G' z) :
    G x < G y := by
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc x y)
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => by
      rw [interior_Icc] at hz
      rw [(hd z (Ioo_subset_Icc_self hz)).deriv]
      exact hpos z hz)
  exact hmono (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy

/-- **Middle root.** Between the coexisting volumes the isotherm crosses the coexistence
pressure once more. -/
theorem vdw_maxwell_middle_root {a b RT vl vg p : ℝ} (hB : 0 < b)
    (hPair : IsVdwMaxwellPair a b RT vl vg p) :
    ∃ w, vl < w ∧ w < vg ∧ maxwellVdwPressure a b RT w = p := by
  have hEq := gibbs_equal hB hPair
  obtain ⟨hl, hlg, -, -, -⟩ := hPair
  obtain ⟨w, hw, hw0⟩ := exists_hasDerivAt_eq_zero
    (f := fun y => maxwellVdwEnergy a b RT y + p * y)
    (f' := fun y => p - maxwellVdwPressure a b RT y) hlg
    (fun y hy => (gibbs_hasDerivAt (a := a) (RT := RT) (p := p) hB
      (hl.trans_le hy.1)).continuousAt.continuousWithinAt)
    hEq.symm
    (fun y hy => gibbs_hasDerivAt (a := a) (RT := RT) (p := p) hB (hl.trans hy.1))
  have hw0' : p - maxwellVdwPressure a b RT w = 0 := hw0
  exact ⟨w, hw.1, hw.2, by linarith⟩

private lemma pair_vieta {a b RT vl w vg p : ℝ} (hB : 0 < b) (hl : b < vl) (hw1 : vl < w)
    (hw2 : w < vg) (hL : maxwellVdwPressure a b RT vl = p)
    (hw : maxwellVdwPressure a b RT w = p) (hG : maxwellVdwPressure a b RT vg = p) :
    p * (vl + w + vg) + -(p * b + RT) = 0 ∧ p * (vl * w + vl * vg + w * vg) = a := by
  have q1 := cubic_of_pressure hB hl hL
  have q2 := cubic_of_pressure hB (hl.trans hw1) hw
  have q3 := cubic_of_pressure hB ((hl.trans hw1).trans hw2) hG
  exact cubic_vieta (c3 := p) (c2 := -(p * b + RT)) (c1 := a) (c0 := -(a * b))
    hw1.ne (hw1.trans hw2).ne hw2.ne
    (by linear_combination q1) (by linear_combination q2) (by linear_combination q3)

/-- **Positive coexistence pressure.** -/
theorem vdw_maxwell_pressure_pos {a b RT vl vg p : ℝ} (hB : 0 < b) (hRT : 0 < RT)
    (hPair : IsVdwMaxwellPair a b RT vl vg p) : 0 < p := by
  obtain ⟨w, hw1, hw2, hw⟩ := vdw_maxwell_middle_root hB hPair
  obtain ⟨hl, hlg, hL, hG, -⟩ := hPair
  obtain ⟨s1, -⟩ := pair_vieta hB hl hw1 hw2 hL hw hG
  have hS : 0 < vl + w + vg - b := by linarith
  have hprod : p * (vl + w + vg - b) = RT := by linear_combination s1
  exact pos_of_mul_eq hS hprod hRT

/-- **Mechanical stability of both coexisting phases:** `∂p/∂v < 0` at `v_l` and at `v_g`. -/
theorem vdw_maxwell_mechanically_stable {a b RT vl vg p : ℝ} (hB : 0 < b) (hRT : 0 < RT)
    (hPair : IsVdwMaxwellPair a b RT vl vg p) :
    deriv (maxwellVdwPressure a b RT) vl < 0 ∧ deriv (maxwellVdwPressure a b RT) vg < 0 := by
  obtain ⟨w, hw1, hw2, hw⟩ := vdw_maxwell_middle_root hB hPair
  have hp := vdw_maxwell_pressure_pos hB hRT hPair
  obtain ⟨hl, hlg, hL, hG, -⟩ := hPair
  obtain ⟨s1, s2⟩ := pair_vieta hB hl hw1 hw2 hL hw hG
  have hvl : 0 < vl := hB.trans hl
  have hvg : 0 < vg := hvl.trans hlg
  have hg : b < vg := hl.trans hlg
  have q1 := cubic_of_pressure hB hl hL
  have q3 := cubic_of_pressure hB hg hG
  constructor
  · rw [(pressure_hasDerivAt (a := a) (RT := RT) hB hl).deriv]
    have hN : -RT * vl ^ 3 + 2 * a * (vl - b) ^ 2 =
        -(vl * (vl - b) * (p * ((w - vl) * (vg - vl)))) := by
      linear_combination (3 * vl - 2 * b) * q1 - 2 * vl ^ 2 * (vl - b) * s1 +
        vl * (vl - b) * s2
    have hpos : 0 < vl * (vl - b) * (p * ((w - vl) * (vg - vl))) :=
      mul_pos (mul_pos hvl (sub_pos.mpr hl))
        (mul_pos hp (mul_pos (sub_pos.mpr hw1) (sub_pos.mpr hlg)))
    exact vdw_slope_neg hB hl (by linarith)
  · rw [(pressure_hasDerivAt (a := a) (RT := RT) hB hg).deriv]
    have hN : -RT * vg ^ 3 + 2 * a * (vg - b) ^ 2 =
        -(vg * (vg - b) * (p * ((vg - vl) * (vg - w)))) := by
      linear_combination (3 * vg - 2 * b) * q3 - 2 * vg ^ 2 * (vg - b) * s1 +
        vg * (vg - b) * s2
    have hpos : 0 < vg * (vg - b) * (p * ((vg - vl) * (vg - w))) :=
      mul_pos (mul_pos hvg (sub_pos.mpr hg))
        (mul_pos hp (mul_pos (sub_pos.mpr hlg) (sub_pos.mpr hw2)))
    exact vdw_slope_neg hB hg (by linarith)

/-- **Thermodynamic stability: the common tangent is a supporting line.** For every `v > b`,
`F(v) ≥ F(v_l) + p v_l − p v`, with equality only at the two coexisting volumes. -/
theorem vdw_maxwell_supporting_line {a b RT vl vg p : ℝ} (hB : 0 < b) (hRT : 0 < RT)
    (hPair : IsVdwMaxwellPair a b RT vl vg p) {v : ℝ} (hv : b < v) :
    maxwellVdwEnergy a b RT vl + p * vl - p * v ≤ maxwellVdwEnergy a b RT v ∧
      (maxwellVdwEnergy a b RT v = maxwellVdwEnergy a b RT vl + p * vl - p * v →
        v = vl ∨ v = vg) := by
  obtain ⟨w, hw1, hw2, hw⟩ := vdw_maxwell_middle_root hB hPair
  have hp := vdw_maxwell_pressure_pos hB hRT hPair
  have hEq := gibbs_equal hB hPair
  obtain ⟨hl, hlg, hL, hG, -⟩ := hPair
  obtain ⟨s1, s2⟩ := pair_vieta hB hl hw1 hw2 hL hw hG
  have q1 := cubic_of_pressure hB hl hL
  have hslope : ∀ x, b < x → (p - maxwellVdwPressure a b RT x) * (x ^ 2 * (x - b)) =
      p * ((x - vl) * (x - w) * (x - vg)) := by
    intro x hx
    have h := slope_identity (a := a) (RT := RT) (p := p) hB hx
    linear_combination h + (x ^ 2 - vl ^ 2) * s1 - (x - vl) * s2 + q1
  have hY : ∀ x, b < x → 0 < x ^ 2 * (x - b) := fun x hx =>
    mul_pos (pow_pos (hB.trans hx) 2) (sub_pos.mpr hx)
  have hd : ∀ x, b < x → HasDerivAt (fun y => maxwellVdwEnergy a b RT y + p * y)
      (p - maxwellVdwPressure a b RT x) x := fun x hx => gibbs_hasDerivAt hB hx
  have key : v ≠ vl → v ≠ vg →
      maxwellVdwEnergy a b RT vl + p * vl < maxwellVdwEnergy a b RT v + p * v := by
    intro hne1 hne2
    rcases lt_or_gt_of_ne hne1 with h1 | h1
    · -- `b < v < v_l`: the slope is negative on `(v, v_l)`.
      exact anti_of_deriv (G := fun y => maxwellVdwEnergy a b RT y + p * y)
        (G' := fun x => p - maxwellVdwPressure a b RT x) h1
        (fun z hz => hd z (hv.trans_le hz.1)) (fun z hz => by
          have hz1 : b < z := hv.trans hz.1
          show p - maxwellVdwPressure a b RT z < 0
          apply neg_of_mul_eq (hY z hz1) (hslope z hz1)
          have hpos : 0 < p * ((vl - z) * (w - z) * (vg - z)) :=
            mul_pos hp (mul_pos (mul_pos (by linarith [hz.2]) (by linarith [hz.2]))
              (by linarith [hz.2]))
          have e : p * ((z - vl) * (z - w) * (z - vg)) =
              -(p * ((vl - z) * (w - z) * (vg - z))) := by ring
          rw [e]
          linarith)
    · rcases lt_or_gt_of_ne hne2 with h2 | h2
      · rcases le_or_gt v w with h3 | h3
        · -- `v_l < v ≤ w`: the slope is positive on `(v_l, v)`.
          exact lt_of_hasDerivAt_pos_on (G := fun y => maxwellVdwEnergy a b RT y + p * y)
            (G' := fun x => p - maxwellVdwPressure a b RT x) h1
            (fun z hz => hd z (hl.trans_le hz.1)) (fun z hz => by
              have hz1 : b < z := hl.trans hz.1
              show 0 < p - maxwellVdwPressure a b RT z
              apply pos_of_mul_eq (hY z hz1) (hslope z hz1)
              have hpos : 0 < p * ((z - vl) * (w - z) * (vg - z)) :=
                mul_pos hp (mul_pos (mul_pos (by linarith [hz.1]) (by linarith [hz.2]))
                  (by linarith [hz.2]))
              have e : p * ((z - vl) * (z - w) * (z - vg)) =
                  p * ((z - vl) * (w - z) * (vg - z)) := by ring
              rw [e]
              exact hpos)
        · -- `w < v < v_g`: the slope is negative on `(v, v_g)`.
          have hlt := anti_of_deriv (G := fun y => maxwellVdwEnergy a b RT y + p * y)
            (G' := fun x => p - maxwellVdwPressure a b RT x) h2
            (fun z hz => hd z (hv.trans_le hz.1)) (fun z hz => by
              have hz1 : b < z := hv.trans hz.1
              show p - maxwellVdwPressure a b RT z < 0
              apply neg_of_mul_eq (hY z hz1) (hslope z hz1)
              have hpos : 0 < p * ((z - vl) * (z - w) * (vg - z)) :=
                mul_pos hp (mul_pos (mul_pos (by linarith [hz.1]) (by linarith [hz.1]))
                  (by linarith [hz.2]))
              have e : p * ((z - vl) * (z - w) * (z - vg)) =
                  -(p * ((z - vl) * (z - w) * (vg - z))) := by ring
              rw [e]
              linarith)
          have hlt' : maxwellVdwEnergy a b RT vg + p * vg <
              maxwellVdwEnergy a b RT v + p * v := hlt
          linarith
      · -- `v > v_g`: the slope is positive on `(v_g, v)`.
        have hlt := lt_of_hasDerivAt_pos_on (G := fun y => maxwellVdwEnergy a b RT y + p * y)
          (G' := fun x => p - maxwellVdwPressure a b RT x) h2
          (fun z hz => hd z ((hl.trans hlg).trans_le hz.1)) (fun z hz => by
            have hz1 : b < z := (hl.trans hlg).trans hz.1
            show 0 < p - maxwellVdwPressure a b RT z
            apply pos_of_mul_eq (hY z hz1) (hslope z hz1)
            exact mul_pos hp (mul_pos (mul_pos (by linarith [hz.1]) (by linarith [hz.1]))
              (by linarith [hz.1])))
        have hlt' : maxwellVdwEnergy a b RT vg + p * vg <
            maxwellVdwEnergy a b RT v + p * v := hlt
        linarith
  by_cases h1 : v = vl
  · rw [h1]
    exact ⟨le_of_eq (by ring), fun _ => Or.inl rfl⟩
  by_cases h2 : v = vg
  · rw [h2]
    exact ⟨le_of_eq (by linear_combination -hEq), fun _ => Or.inr rfl⟩
  have hk := key h1 h2
  exact ⟨by linarith, fun h => by exfalso; linarith⟩

/-- Two Maxwell pairs at the same temperature cannot lie one entirely to the left of the other:
otherwise `∂p/∂v` would have four distinct zeros. -/
private lemma not_separated {a b RT vl vg p vl' vg' p' : ℝ} (hB : 0 < b) (hRT : 0 < RT)
    (h₁ : IsVdwMaxwellPair a b RT vl vg p) (h₂ : IsVdwMaxwellPair a b RT vl' vg' p')
    (hsep : vg ≤ vl') : False := by
  obtain ⟨w, hw1, hw2, hw⟩ := vdw_maxwell_middle_root hB h₁
  obtain ⟨w', hw1', hw2', hw'⟩ := vdw_maxwell_middle_root hB h₂
  obtain ⟨hl, hlg, hL, hG, -⟩ := h₁
  obtain ⟨hl', hlg', hL', hG', -⟩ := h₂
  obtain ⟨x1, hx1a, hx1b, hN1⟩ := rolle_crit hB hl hw1 hL hw
  obtain ⟨x2, hx2a, hx2b, hN2⟩ := rolle_crit hB (hl.trans hw1) hw2 hw hG
  obtain ⟨x3, hx3a, hx3b, hN3⟩ := rolle_crit hB hl' hw1' hL' hw'
  obtain ⟨x4, hx4a, hx4b, hN4⟩ := rolle_crit hB (hl'.trans hw1') hw2' hw' hG'
  have hc := cubic_four_roots (c3 := -RT) (c2 := 2 * a) (c1 := -(4 * a * b))
    (c0 := 2 * a * b ^ 2) (by linarith : x1 < x2) (by linarith : x2 < x3)
    (by linarith : x3 < x4) (by linear_combination hN1) (by linear_combination hN2)
    (by linear_combination hN3) (by linear_combination hN4)
  linarith

/-- **Uniqueness of the Maxwell pair** at a given temperature. -/
theorem vdw_maxwell_pair_unique {a b RT vl vg p vl' vg' p' : ℝ} (hB : 0 < b) (hRT : 0 < RT)
    (h₁ : IsVdwMaxwellPair a b RT vl vg p) (h₂ : IsVdwMaxwellPair a b RT vl' vg' p') :
    vl = vl' ∧ vg = vg' ∧ p = p' := by
  have hS₁ := fun v (hv : b < v) => vdw_maxwell_supporting_line hB hRT h₁ hv
  have hS₂ := fun v (hv : b < v) => vdw_maxwell_supporting_line hB hRT h₂ hv
  have hE₁ := gibbs_equal hB h₁
  have hE₂ := gibbs_equal hB h₂
  have hsep₁ := fun hsep => not_separated hB hRT h₁ h₂ hsep
  have hsep₂ := fun hsep => not_separated hB hRT h₂ h₁ hsep
  obtain ⟨hl, hlg, -, -, -⟩ := h₁
  obtain ⟨hl', hlg', -, -, -⟩ := h₂
  have hg : b < vg := hl.trans hlg
  have hg' : b < vg' := hl'.trans hlg'
  -- Supporting-line inequalities at the other pair's volumes.
  have i1 := (hS₁ vl' hl').1
  have i2 := (hS₁ vg' hg').1
  have i3 := (hS₂ vl hl).1
  have i4 := (hS₂ vg hg).1
  rcases lt_trichotomy p p' with hpp | hpp | hpp
  · -- `p < p'` forces `v_g' ≤ v_l`.
    exfalso
    apply hsep₂
    by_contra hcon
    push_neg at hcon
    have : 0 < (p' - p) * (vg' - vl) := mul_pos (by linarith) (by linarith)
    nlinarith
  · -- Equal pressures: both tangent lines coincide, so the contact points coincide.
    rw [← hpp] at i3 hE₂
    have hEq1 : maxwellVdwEnergy a b RT vl' = maxwellVdwEnergy a b RT vl + p * vl - p * vl' := by
      linarith
    have hEq2 : maxwellVdwEnergy a b RT vg' = maxwellVdwEnergy a b RT vl + p * vl - p * vg' := by
      linarith
    have c1 := (hS₁ vl' hl').2 hEq1
    have c2 := (hS₁ vg' hg').2 hEq2
    rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
    all_goals first
      | exact ⟨c1.symm, c2.symm, hpp⟩
      | (exfalso; linarith)
  · -- `p' < p` forces `v_g ≤ v_l'`.
    exfalso
    apply hsep₁
    by_contra hcon
    push_neg at hcon
    have : 0 < (p - p') * (vg - vl') := mul_pos (by linarith) (by linarith)
    nlinarith

/-- **No coexistence at or above the critical temperature.** If `8a ≤ 27 b RT`
(`T ≥ T_c = 8a/(27Rb)` with `RT = R T`), there is no Maxwell pair. -/
theorem vdw_no_maxwell_pair_of_supercritical {a b RT vl vg p : ℝ} (hA : 0 < a) (hB : 0 < b)
    (hT : 8 * a ≤ 27 * b * RT) : ¬ IsVdwMaxwellPair a b RT vl vg p := by
  intro hPair
  obtain ⟨w, hw1, hw2, hw⟩ := vdw_maxwell_middle_root hB hPair
  obtain ⟨hl, hlg, hL, hG, -⟩ := hPair
  have crit : ∀ x, b < x → -RT * x ^ 3 + 2 * a * (x - b) ^ 2 = 0 → x = 3 * b := by
    intro x hx hN
    have hx3 : 0 < x ^ 3 := pow_pos (hB.trans hx) 3
    have h1 : 8 * a * x ^ 3 ≤ 27 * b * RT * x ^ 3 := mul_le_mul_of_nonneg_right hT hx3.le
    have h2 : 2 * a * ((x - 3 * b) ^ 2 * (4 * x - 3 * b)) =
        8 * a * x ^ 3 - 27 * b * RT * x ^ 3 := by
      linear_combination (-27 * b) * hN
    have h4 : (x - 3 * b) ^ 2 = 0 := by
      by_contra hne
      have hsq : 0 < (x - 3 * b) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      have : 0 < 2 * a * ((x - 3 * b) ^ 2 * (4 * x - 3 * b)) :=
        mul_pos (by linarith) (mul_pos hsq (by linarith))
      linarith
    have h5 : x - 3 * b = 0 := (pow_eq_zero_iff two_ne_zero).mp h4
    linarith
  obtain ⟨x1, hx1a, hx1b, hN1⟩ := rolle_crit hB hl hw1 hL hw
  obtain ⟨x2, hx2a, hx2b, hN2⟩ := rolle_crit hB (hl.trans hw1) hw2 hw hG
  have e1 := crit x1 (hl.trans hx1a) hN1
  have e2 := crit x2 ((hl.trans hw1).trans hx2a) hN2
  linarith

end Coelestis.Thermodynamics
