import Coelestis.Plasma.MHDLineTiedEnergyCriterion

set_option autoImplicit false

open Coelestis.Plasma

open Set
open scoped ContDiff

example : ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ u 0 = 0 ∧ u 1 = 0 ∧
    (∫ s in (0 : ℝ)..1, (-1 : ℝ) * deriv u s ^ 2) < 0 :=
  mhd_line_tied_negative_tension 1 one_pos (fun _ => -1) continuous_const (1 / 2)
    (by constructor <;> norm_num) (by norm_num)
