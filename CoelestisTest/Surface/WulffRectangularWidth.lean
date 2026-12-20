import Coelestis.Surface.WulffRectangularWidth

set_option autoImplicit false

open Set MeasureTheory

namespace Coelestis.Surface

example : rectangularWidthEnergy 1 2 1 2 = 4 := by
  norm_num [rectangularWidthEnergy]

example : 4 * 1 * 2 * (volume : Measure (ℝ × ℝ)).real
    (Icc 0 1 ×ˢ Icc 0 2) = rectangularWidthEnergy 1 2 1 2 ^ 2 := by
  have h := rectangularWidthEnergy_area_bound (K := Icc 0 1 ×ˢ Icc 0 2)
    (a := 1) (b := 2) (x₀ := 0) (x₁ := 1) (y₀ := 0) (y₁ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (isClosed_Icc.prod isClosed_Icc) Subset.rfl
  simpa using h.2.mpr ⟨rfl, by norm_num⟩

end Coelestis.Surface
