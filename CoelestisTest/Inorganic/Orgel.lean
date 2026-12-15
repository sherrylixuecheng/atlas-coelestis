import Coelestis.Inorganic.Orgel
import Mathlib.Tactic.NormNum

/-! Nonzero-field witnesses, reversed branch ordering and zero-field
degeneracy for the fixed-spin D Orgel model (IC-06). -/

set_option autoImplicit false

namespace Coelestis.Inorganic.Test

open Polynomial

/-- A positive field with unit Dq satisfies the barycentre and gap hypotheses. -/
example : ∃ e t : ℝ, 2 * e + 3 * t = 0 ∧ e - t = 10 * 1 ∧ t < e :=
  ⟨6, -4, by norm_num, by norm_num, by norm_num⟩

/-- On reversing the signed field, E is lower and the positive transition
energy is still ten in the chosen units. -/
example : (-6 : ℝ) < 4 ∧ (0 < (10 : ℝ) ∧
    (10 = (-6 : ℝ) - 4 ∨ 10 = 4 - (-6 : ℝ))) := by
  have hGap : (-6 : ℝ) - 4 = 10 * (-1 : ℝ) := by norm_num
  refine ⟨(orgel_d_order (-6) 4 (-1) hGap).2.1.mpr (by norm_num), ?_⟩
  exact (orgel_d_transition (-6) 4 (-1) 10 hGap).mpr (by norm_num)

/-- The zero-field characteristic polynomial has one orbital root of
multiplicity five. -/
example : (orgelDHamiltonian 0 0).charpoly = X ^ 5 := by
  simpa [← pow_add] using orgel_d_charpoly 0 0 0 (by norm_num) (by norm_num)

end Coelestis.Inorganic.Test
