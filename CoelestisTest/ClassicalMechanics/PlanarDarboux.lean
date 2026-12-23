import Coelestis.ClassicalMechanics.PlanarDarboux

/-! Tests for the planar Darboux coordinates of a variable density. -/

set_option autoImplicit false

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

/-- `planar_darboux` applied at the origin: a local chart around `(0, 0)` whose map is the
explicit coordinate change, and the pulled-back area form is `ρ` times the standard one. At
`z = (0, 0)`, `v = (0, 1)`, `w = (1, 0)` this reads `ρ(0, 0) · 1 = 2`. -/
example : ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
    ((0 : ℝ), (0 : ℝ)) ∈ e.source ∧ (e : (ℝ × ℝ) → ℝ × ℝ) = planarDarbouxCoordinates sampleDensity ∧
    (fderiv ℝ e (0, 0) (0, 1)).2 * (fderiv ℝ e (0, 0) (1, 0)).1 -
      (fderiv ℝ e (0, 0) (0, 1)).1 * (fderiv ℝ e (0, 0) (1, 0)).2 = 2 := by
  obtain ⟨e, ha, hcoe, -, -, hform⟩ :=
    planar_darboux sampleDensity sampleDensity_smooth (0, 0) sampleDensity_nonzero
  refine ⟨e, ha, hcoe, ?_⟩
  rw [hform]
  norm_num [sampleDensity]

end Coelestis.ClassicalMechanics
