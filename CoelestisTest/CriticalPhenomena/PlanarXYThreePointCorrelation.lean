import CoelestisStatements.CriticalPhenomena.PlanarXYThreePointCorrelation

/-! CP-22 · Finite-box saturation and a quantitative free-limit consequence. -/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

-- An actual nearest-neighbor pair in the free unit box saturates the centered bound
-- at zero coupling when the reference site is one endpoint.
example :
    (planarXYCorrelation 1 0 (0, 0) (1, 0) -
      planarXYCorrelation 1 0 (0, 0) (0, 0) *
        planarXYCorrelation 1 0 (1, 0) (0, 0)) ^ 2 =
      (1 - planarXYCorrelation 1 0 (0, 0) (0, 0) ^ 2) *
        (1 - planarXYCorrelation 1 0 (1, 0) (0, 0) ^ 2) := by
  rw [planarXYCorrelation_self, planarXYCorrelation_symm 1 0 (1, 0) (0, 0)]
  ring

-- Two correlations of at least 9/10 with the same reference site force 31/50.
example {β : ℝ} (hβ : 0 ≤ β) (x y z : ℤ × ℤ)
    (hx : 9 / 10 ≤ FreeXY.freeCorrelation β x z) (hy : 9 / 10 ≤ FreeXY.freeCorrelation β y z) :
    31 / 50 ≤ FreeXY.freeCorrelation β x y := by
  have h := planarXY_free_correlation_lower_of_common_site hβ
    (r := 9 / 10) (by norm_num) x y z hx hy
  norm_num at h
  exact h

end Coelestis.CriticalPhenomena
