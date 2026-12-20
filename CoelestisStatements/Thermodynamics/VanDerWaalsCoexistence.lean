import CoelestisStatements.Thermodynamics.VanDerWaalsMaxwell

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

Statement file: it imports the TH-25 statement module (not only Mathlib) because the pair is
defined through `maxwellVdwPressure` and `maxwellVdwEnergy`, which the proof shares with TH-25.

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

/-- **Middle root.** Between the coexisting volumes the isotherm crosses the coexistence
pressure once more. -/
theorem vdw_maxwell_middle_root {a b RT vl vg p : ℝ} (hB : 0 < b)
    (hPair : IsVdwMaxwellPair a b RT vl vg p) :
    ∃ w, vl < w ∧ w < vg ∧ maxwellVdwPressure a b RT w = p := by
  sorry

/-- **Positive coexistence pressure.** -/
theorem vdw_maxwell_pressure_pos {a b RT vl vg p : ℝ} (hB : 0 < b) (hRT : 0 < RT)
    (hPair : IsVdwMaxwellPair a b RT vl vg p) : 0 < p := by
  sorry

/-- **Mechanical stability of both coexisting phases:** `∂p/∂v < 0` at `v_l` and at `v_g`. -/
theorem vdw_maxwell_mechanically_stable {a b RT vl vg p : ℝ} (hB : 0 < b) (hRT : 0 < RT)
    (hPair : IsVdwMaxwellPair a b RT vl vg p) :
    deriv (maxwellVdwPressure a b RT) vl < 0 ∧ deriv (maxwellVdwPressure a b RT) vg < 0 := by
  sorry

/-- **Thermodynamic stability: the common tangent is a supporting line.** For every `v > b`,
`F(v) ≥ F(v_l) + p v_l − p v`, with equality only at the two coexisting volumes. -/
theorem vdw_maxwell_supporting_line {a b RT vl vg p : ℝ} (hB : 0 < b) (hRT : 0 < RT)
    (hPair : IsVdwMaxwellPair a b RT vl vg p) {v : ℝ} (hv : b < v) :
    maxwellVdwEnergy a b RT vl + p * vl - p * v ≤ maxwellVdwEnergy a b RT v ∧
      (maxwellVdwEnergy a b RT v = maxwellVdwEnergy a b RT vl + p * vl - p * v →
        v = vl ∨ v = vg) := by
  sorry

/-- **Uniqueness of the Maxwell pair** at a given temperature. -/
theorem vdw_maxwell_pair_unique {a b RT vl vg p vl' vg' p' : ℝ} (hB : 0 < b) (hRT : 0 < RT)
    (h₁ : IsVdwMaxwellPair a b RT vl vg p) (h₂ : IsVdwMaxwellPair a b RT vl' vg' p') :
    vl = vl' ∧ vg = vg' ∧ p = p' := by
  sorry

/-- **No coexistence at or above the critical temperature.** If `8a ≤ 27 b RT`
(`T ≥ T_c = 8a/(27Rb)` with `RT = R T`), there is no Maxwell pair. -/
theorem vdw_no_maxwell_pair_of_supercritical {a b RT vl vg p : ℝ} (hA : 0 < a) (hB : 0 < b)
    (hT : 8 * a ≤ 27 * b * RT) : ¬ IsVdwMaxwellPair a b RT vl vg p := by
  sorry

end Coelestis.Thermodynamics
