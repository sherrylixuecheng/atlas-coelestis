import Coelestis.Plasma.MHDLineTiedEnergyCriterion

set_option autoImplicit false

open Coelestis.Plasma

open Set
open scoped ContDiff

example : ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ u 0 = 0 ∧ u 1 = 0 ∧
    (∫ s in (0 : ℝ)..1, (-1 : ℝ) * deriv u s ^ 2) < 0 :=
  mhd_line_tied_negative_tension 1 one_pos (fun _ => -1) continuous_const (1 / 2)
    (by constructor <;> norm_num) (by norm_num)

/-- Sign-changing tension `T s = s − 1/2` on a line of length `L = 2`, negative near `s = 1/4`:
a line-tied perturbation of negative energy exists. -/
example : ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ u 0 = 0 ∧ u 2 = 0 ∧
    (∫ s in (0 : ℝ)..2, (s - 1 / 2) * deriv u s ^ 2) < 0 :=
  mhd_line_tied_negative_tension 2 two_pos (fun s => s - 1 / 2)
    (continuous_id.sub continuous_const) (1 / 4) (by constructor <;> norm_num) (by norm_num)

/-- Non-negative, non-constant tension `T s = s` on `[0, 3]`: every line-tied perturbation has
non-negative energy (the converse direction of the criterion). -/
example : ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → u 0 = 0 → u 3 = 0 →
    0 ≤ ∫ s in (0 : ℝ)..3, s * deriv u s ^ 2 :=
  (mhd_line_tied_energy_iff_tension 3 (by norm_num) (fun s => s) continuous_id).mpr
    (fun s hs => hs.1)
