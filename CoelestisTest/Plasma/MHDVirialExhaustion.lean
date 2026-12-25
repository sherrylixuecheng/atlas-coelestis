import Coelestis.Plasma.MHDVirialExhaustion

/-! Tests for the weak cutoff virial argument (PL-14). -/

set_option autoImplicit false
namespace Coelestis.Plasma

open MeasureTheory Filter

/-- Known answer: for `μ = 2`, `p = 1`, `B = (1, 2, 2)` (so `|B|² = 9`) the diagonal
stress is `p + |B|²/(2μ) - B₀²/μ = 1 + 9/4 - 1/2 = 11/4`. -/
example : mhdStress 2 1 ![1, 2, 2] 0 0 = 11 / 4 := by
  norm_num [mhdStress, Fin.sum_univ_three]

/-- Known answer: the off-diagonal Maxwell stress is `-B₀ B₁ / μ = -1`. -/
example : mhdStress 2 1 ![1, 2, 2] 0 1 = -1 := by
  norm_num [mhdStress]

/-- Known answer: the trace is `3p + |B|²/(2μ) = 3 + 9/4 = 21/4`, computed directly
from the definition. -/
example : (∑ i, mhdStress 2 1 ![1, 2, 2] i i) = 21 / 4 := by
  norm_num [mhdStress, Fin.sum_univ_three]

/-- Witness on Lebesgue measure on `ℝ` with genuine cutoff tests: `D n x` is the
identity for `|x| ≤ n` and vanishes outside, so `hinside` holds only eventually in
`n`. The theorem's conclusion forces vacuum, so the only admissible fields are
`p = 0`, `B = 0`; the instance checks that these hypotheses hold together. -/
example : ∀ᵐ x : ℝ ∂volume, (fun _ : ℝ => (0 : ℝ)) x = 0 ∧
    ∀ i : Fin 3, (fun (_ : ℝ) (_ : Fin 3) => (0 : ℝ)) x i = 0 := by
  refine mhd_no_confinement_of_cutoff_tests volume 1 (fun _ => 0) (fun _ _ => 0) one_pos
    (ae_of_all _ fun _ => le_rfl)
    (fun n x i j => if |x| ≤ n then (if i = j then 1 else 0) else 0) ?_ (fun _ => 0)
    (integrable_zero _ _ _) ?_ ?_ ?_ ?_
  · refine ae_of_all _ fun x => ?_
    filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with n hn i j
    have hx : |x| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    simp [hx]
  all_goals simp [mhdStress, aestronglyMeasurable_const]

end Coelestis.Plasma
