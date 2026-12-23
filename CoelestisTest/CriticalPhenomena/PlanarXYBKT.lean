import CoelestisStatements.CriticalPhenomena.PlanarXYBKT

/-! CP-22 smoke tests for the planar XY BKT transition statement. -/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/- The finite box has an actual site, so the underlying configuration type is inhabited. -/
example : ∃ x : ℤ × ℤ, x ∈ planarXYBox 0 := by
  exact ⟨(0, 0), by decide⟩

/- Directly applying the statement exposes its positive critical inverse temperature. -/
example : ∃ βc : ℝ, 0 < βc := by
  obtain ⟨correlation, βc, hβc, _, _, _⟩ := planarXY_bkt_transition
  exact ⟨βc, hβc⟩

/- Known answer for the square-radius definition. -/
example : planarXYRadius (3, -4) (0, 0) = 4 := by decide

end Coelestis.CriticalPhenomena

namespace Coelestis.CriticalPhenomena

/- The radius-zero box is exactly the singleton origin, giving a concrete
   non-vacuity check for the finite-volume definitions used by CP-22. -/
example : planarXYBox 0 = ({(0, 0)} : Finset (ℤ × ℤ)) := by
  ext x
  simp [planarXYBox]

/- The correlation observable at coincident sites is the constant one before
   integration, for every box size and every site. -/
example (n : ℕ) (x : ℤ × ℤ) : planarXYDot n (fun _ => (0 : ℝ)) x x = 1 := by
  simp [planarXYDot, planarXYAngle]

end Coelestis.CriticalPhenomena
