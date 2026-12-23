import Coelestis.Thermodynamics.VanDerWaalsCoexistence

/-!
# Tests for van der Waals coexistence volumes (TH-11 extension)

Known answers for `a = 27`, `b = 1`, where `T_c` corresponds to `RT = 8` and `p_c = 1` at
`v_c = 3`. A concrete Maxwell pair is not exhibited: its existence below `T_c` is the part of
TH-11 that this module does not prove (equal areas need a transcendental equation). Instead the
tests check that the hypotheses `0 < b`, `0 < RT`, `b < v_l < v_g` and equal pressures can hold
together, and that the theorems reject configurations that are not coexistence pairs.
-/

set_option autoImplicit false

open Coelestis.Thermodynamics

/-- Known answer: the critical isotherm passes through `(v_c, p_c) = (3, 1)`. -/
example : maxwellVdwPressure 27 1 8 3 = 1 := by
  norm_num [maxwellVdwPressure]

/-- Equal pressures below `T_c` (`RT = 6`, i.e. `T = 3T_c/4`): `p(3/2) = p(3) = 0`. -/
example : maxwellVdwPressure 27 1 6 (3 / 2) = 0 ∧ maxwellVdwPressure 27 1 6 3 = 0 := by
  constructor <;> norm_num [maxwellVdwPressure]

/-- The ordering and sign hypotheses of these equal-pressure volumes hold together. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 6 ∧ (1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 3 := by
  norm_num

/-- These equal-pressure volumes are not a Maxwell pair: coexistence pressure is positive. -/
example : ¬ IsVdwMaxwellPair 27 1 6 (3 / 2) 3 0 := fun h =>
  lt_irrefl (0 : ℝ) (vdw_maxwell_pressure_pos (by norm_num) (by norm_num) h)

/-- At the critical temperature there is no Maxwell pair at all. -/
example (vl vg p : ℝ) : ¬ IsVdwMaxwellPair 27 1 8 vl vg p :=
  vdw_no_maxwell_pair_of_supercritical (by norm_num) (by norm_num) (by norm_num)

/-- Known answer for `IsVdwMaxwellPair`: the ordering `v_l < v_g` is part of the definition,
so swapping the two equal-pressure volumes is rejected. -/
example : ¬ IsVdwMaxwellPair 27 1 6 3 (3 / 2) 0 := fun h => by
  have := h.2.1
  norm_num at this

/-- Uniqueness: two Maxwell pairs on the same subcritical isotherm agree. -/
example (vl vg p vl' vg' p' : ℝ) (h : IsVdwMaxwellPair 27 1 6 vl vg p)
    (h' : IsVdwMaxwellPair 27 1 6 vl' vg' p') : vl = vl' ∧ vg = vg' ∧ p = p' :=
  vdw_maxwell_pair_unique (by norm_num) (by norm_num) h h'
