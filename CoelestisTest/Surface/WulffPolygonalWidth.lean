import Coelestis.Surface.WulffPolygonalWidth

/-! SF-09 tests for rectangular anisotropy on a closed polygonal walk. -/

set_option autoImplicit false

open Set MeasureTheory

namespace Coelestis.Surface

private def boundaryWalk : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, 2)
  | 3 => (0, 2)
  | _ => (0, 0)

private theorem boundaryWalk_energy : rectangularPolygonalEnergy 1 2 boundaryWalk 4 = 4 := by
  norm_num [rectangularPolygonalEnergy, Finset.sum_range_succ, boundaryWalk]

example : rectangularPolygonalEnergy 1 2 boundaryWalk 4 = 4 := boundaryWalk_energy

/-- The filled 1-by-2 rectangle attains the bound at paired tensions 1 and 2. -/
example : 4 * 1 * 2 * (volume : Measure (ℝ × ℝ)).real
    (Icc 0 1 ×ˢ Icc 0 2) = rectangularPolygonalEnergy 1 2 boundaryWalk 4 ^ 2 := by
  have hBounds := rectangularPolygonalEnergy_area_bound
    (K := Icc 0 1 ×ˢ Icc 0 2) (a := 1) (b := 2) (x₀ := 0) (x₁ := 1)
    (y₀ := 0) (y₁ := 2) (p := boundaryWalk) (n := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (isClosed_Icc.prod isClosed_Icc) Subset.rfl rfl
    ⟨0, by decide, rfl⟩ ⟨1, by decide, rfl⟩
    ⟨0, by decide, rfl⟩ ⟨2, by decide, rfl⟩
  apply le_antisymm hBounds.1
  rw [boundaryWalk_energy, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 : ℝ) - 0),
    ENNReal.toReal_ofReal (by norm_num : 0 ≤ (2 : ℝ) - 0)]
  norm_num

end Coelestis.Surface
