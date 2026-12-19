import Coelestis.CriticalPhenomena.PlanarXYTestInterval

section

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

example : planarXYDiamondSum 2 1 0 = 0 := planarXY_diamond_zero_sum 2 1 (by decide) (by decide)

example : planarXYSubunit.Nonempty := planarXY_subunit_nonempty

end Coelestis.CriticalPhenomena

end

section

open Coelestis.CriticalPhenomena Coelestis.CriticalPhenomena.FreeXY

example : (0 : ℝ) ∉ planarXYSubunit := by simp [subunit_iff_minimal_box]

example : ∃ β : ℝ, 0 < β ∧ planarXYDiamondSum 2 1 β < 1 := by
  obtain ⟨ε,hε,h⟩ := planarXY_positive_test_interval 2 1 (by decide) (by decide)
  exact ⟨ε/2, by positivity, h _ (by positivity) (by linarith)⟩

example : planarXYDiamondSum 2 1 0 ≤ planarXYDiamondSum 5 1 1 :=
  diamond_compare (by decide) (by decide) (by decide) le_rfl zero_le_one

end
