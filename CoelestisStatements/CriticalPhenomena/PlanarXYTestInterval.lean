import CoelestisStatements.CriticalPhenomena.PlanarXYDiamond
import CoelestisStatements.CriticalPhenomena.PlanarXYZeroCoupling
import CoelestisStatements.CriticalPhenomena.PlanarXYFreeLimit

/-!
# CP-22 · Positive-temperature interval for a finite diamond test

For each nonempty diamond fitting in the box, every reference-point
correlation in the diamond sum vanishes at zero coupling. Finite-volume
continuity yields a whole positive interval on which the test is below
one. In particular this proves nonemptiness of the testing set used by
the conditional transition theorem. No box-monotonicity or spatial
correlation inequality follows from this argument.
-/

section

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.CriticalPhenomena

theorem planarXY_diamond_zero_sum (m n : ℕ) (hn : 0 < n) (hm : 2 * n ≤ m) :
    planarXYDiamondSum m n 0 = 0 := by
  sorry

theorem planarXY_positive_test_interval (m n : ℕ) (hn : 0 < n) (hm : 2 * n ≤ m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ β : ℝ, 0 < β → β < ε → planarXYDiamondSum m n β < 1 := by
  sorry

theorem planarXY_subunit_nonempty : planarXYSubunit.Nonempty := by
  sorry

end Coelestis.CriticalPhenomena

end

/-!
# CP-22 · The finite diamond tests form an initial open interval

Box monotonicity reduces the volume search to the smallest admissible
square for each diamond. Temperature monotonicity makes successful tests
downward closed within positive inverse temperatures. Finite-volume
continuity excludes a finite upper endpoint. The identification of this
endpoint with the BKT transition still requires the spatial inequalities.
-/

section

set_option autoImplicit false
open Filter Topology Set
namespace Coelestis.CriticalPhenomena.FreeXY

/-- A successful larger free box cannot improve the test at smaller β. -/
theorem diamond_compare {m M n : ℕ} (hn : 0 < n) (hm : 2*n ≤ m) (hM : m ≤ M)
    {β γ : ℝ} (hb : 0 ≤ β) (hg : β ≤ γ) :
    planarXYDiamondSum m n β ≤ planarXYDiamondSum M n γ := by
  sorry

/-- At a fixed diamond radius only the smallest enclosing box is needed. -/
theorem subunit_iff_minimal_box (β : ℝ) :
    β ∈ planarXYSubunit ↔ 0 < β ∧ ∃ n : ℕ, 0 < n ∧ planarXYDiamondSum (2*n) n β < 1 := by
  sorry

/-- Without a boundedness assumption, a successful test exists precisely
when β is positive and a strictly larger inverse temperature passes a test. -/
theorem subunit_iff_larger (β : ℝ) :
    β ∈ planarXYSubunit ↔ 0 < β ∧ ∃ γ ∈ planarXYSubunit, β < γ := by
  sorry

/-- Boundedness is the remaining input for a finite endpoint of the test set. -/
theorem subunit_interval (h : BddAbove planarXYSubunit) :
    0 < sSup planarXYSubunit ∧ planarXYSubunit = Ioo 0 (sSup planarXYSubunit) := by
  sorry

theorem subunit_sup_pos (h : BddAbove planarXYSubunit) :
    0 < sSup planarXYSubunit := by
  sorry

end Coelestis.CriticalPhenomena.FreeXY

end
