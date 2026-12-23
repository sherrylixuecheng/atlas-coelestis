import CoelestisStatements.CondensedMatter.LiebMattisTrimer
import Mathlib

/-!
# CD-22 · Lieb–Mattis ordering for an unequal-exchange trimer

The polarized energy of the open spin-half trimer is (a+b)/4. In each
minority-spin block the shifted exchange is minus one half of the
weighted path Laplacian. Completing a square at its largest eigenvalue
a+b+√(a²−ab+b²) gives the exact ground energy for arbitrary positive
bond strengths. The equality conditions force both minority-spin block
sums and the polarized amplitudes to vanish, hence total spin one half.
-/

set_option autoImplicit false
namespace Coelestis.CondensedMatter

/-- Largest eigenvalue of the weighted open-trimer path Laplacian. -/
noncomputable def unequalTrimerLaplaceTop (a b : ℝ) : ℝ :=
  a + b + Real.sqrt (a ^ 2 - a * b + b ^ 2)

/-- Exchange energy with the bonds adjacent to the minority-spin
coordinate block in the order `b,a`. -/
noncomputable def unequalTrimerEnergy (a b : ℝ) (v : Fin 8 → ℝ) : ℝ :=
  (a + b) / 4 * trimerNormSq v -
    (b * ((v 2 - v 3) ^ 2 + (v 5 - v 6) ^ 2) +
      a * ((v 4 - v 3) ^ 2 + (v 7 - v 6) ^ 2)) / 2

/-- Exact ground energy and spin for all positive open-trimer bond strengths. -/
theorem unequal_trimer_ground_spin_half (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let e := (a + b) / 4 - unequalTrimerLaplaceTop a b / 2
    (∀ v, e * trimerNormSq v ≤ unequalTrimerEnergy a b v) ∧
      (∃ v : Fin 8 → ℝ, v ≠ 0 ∧ unequalTrimerEnergy a b v = e * trimerNormSq v) ∧
      (∀ v, unequalTrimerEnergy a b v = e * trimerNormSq v →
        trimerTotalSpinSq v = fun i => 3 / 4 * v i) := by
  sorry

end Coelestis.CondensedMatter
