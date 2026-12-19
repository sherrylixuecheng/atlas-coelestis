import Coelestis.ClassicalMechanics.PlanarDarboux

/-! Tests for the planar Darboux coordinates of a variable density. -/

namespace Coelestis.ClassicalMechanics

open scoped ContDiff

private def sampleDensity (z : ℝ × ℝ) : ℝ := 2 + z.1

private theorem sampleDensity_smooth : ContDiff ℝ ∞ sampleDensity :=
  contDiff_const.add contDiff_fst

private theorem sampleDensity_nonzero : sampleDensity (0, 0) ≠ 0 := by
  norm_num [sampleDensity]

/-- The assumptions hold for a smooth density that varies with the first coordinate. -/
example : ∃ ρ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ ρ (0, 0) ≠ 0 ∧ ρ (0, 0) ≠ ρ (1, 0) :=
  ⟨sampleDensity, sampleDensity_smooth, sampleDensity_nonzero, by norm_num [sampleDensity]⟩

/-- The explicit coordinate change integrates the test density in the second variable. -/
example (x y : ℝ) : planarDarbouxCoordinates sampleDensity (x, y) = (x, (2 + x) * y) := by
  simp [planarDarbouxCoordinates, sampleDensity]
  ring

end Coelestis.ClassicalMechanics
