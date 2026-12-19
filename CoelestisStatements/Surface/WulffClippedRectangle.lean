import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Tactic

/-!
# SF-09 · Wulff minimization for rectangles with one corner cut

The admissible planar shapes have the four signed coordinate normals and
the northeast diagonal normal. A rectangle of width `u` and height `v`
loses a right isosceles triangle of leg `d`, with `0 ≤ d ≤ min u v`.
Its area is `uv - d²/2`. The weighted edge lengths give energy
`b*u + a*v - c*d`, where `a` and `b` are sums of opposite tensions and
`c` is the sum of the two cut-side tensions minus the diagonal tension
times `√2`. When `0 ≤ c ≤ min a b` and `a,b > 0`, the five Wulff
half-spaces give parameters `(a,b,c)` up to translation. At the same area,
a sum-of-squares identity proves minimality and uniqueness of these
parameters. The Minkowski sum of two admissible shapes adds their three
parameters, and the linear area coefficient equals the edge energy. The
area and edge lengths use their polygon formulas, with the comparison
restricted to the five specified normals.

Historical reference: G. Wulff (1901), doi:10.1524/zkri.1901.34.1.449.
-/

set_option autoImplicit false

open scoped Pointwise

namespace Coelestis.Surface

/-- A corner-cut rectangle in coordinates measured from its northeast corner. -/
def clippedRectangle (u v d : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ u ∧ 0 ≤ p.2 ∧ p.2 ≤ v ∧ d ≤ p.1 + p.2}

/-- The area of the rectangle minus the clipped triangle. -/
noncomputable def clippedRectangleArea (u v d : ℝ) : ℝ := u * v - d ^ 2 / 2

/-- The edge energy in terms of opposite tension sums and the tension difference at the cut. -/
def clippedRectangleEnergy (a b c u v d : ℝ) : ℝ := b * u + a * v - c * d

/-- The intersection of the five Wulff half-spaces, in northeast-corner coordinates.
Here `diagonal` is the diagonal unit-normal tension multiplied by `√2`. -/
theorem clippedRectangle_wulff_coordinates (east west north south diagonal x y : ℝ) :
    (x ≤ east ∧ -west ≤ x ∧ y ≤ north ∧ -south ≤ y ∧ x + y ≤ diagonal) ↔
      (east - x, north - y) ∈
        clippedRectangle (east + west) (north + south) (east + north - diagonal) := by
  sorry

/-- The reduced energy agrees with the five tension-weighted edge lengths.
The diagonal edge has length `√2 * d`, hence its contribution is `diagonal * d`. -/
theorem clippedRectangle_weighted_edges (east west north south diagonal u v d : ℝ) :
    east * (v - d) + west * v + north * (u - d) + south * u + diagonal * d =
      clippedRectangleEnergy (east + west) (north + south) (east + north - diagonal) u v d := by
  sorry

/-- Minkowski addition adds the widths, heights and clipping lengths. -/
theorem clippedRectangle_minkowski_add
    {u₁ v₁ d₁ u₂ v₂ d₂ : ℝ}
    (hd₁ : 0 ≤ d₁) (hu₁ : d₁ ≤ u₁) (hv₁ : d₁ ≤ v₁)
    (hd₂ : 0 ≤ d₂) (hu₂ : d₂ ≤ u₂) (hv₂ : d₂ ≤ v₂) :
    clippedRectangle u₁ v₁ d₁ + clippedRectangle u₂ v₂ d₂ =
      clippedRectangle (u₁ + u₂) (v₁ + v₂) (d₁ + d₂) := by
  sorry

/-- The edge energy is the first-order area coefficient of the Minkowski expansion. -/
theorem clippedRectangle_parallel_area (a b c u v d t : ℝ) :
    clippedRectangleArea (u + t * a) (v + t * b) (d + t * c) =
      clippedRectangleArea u v d + t * clippedRectangleEnergy a b c u v d +
        t ^ 2 * clippedRectangleArea a b c := by
  sorry

/-- At the Wulff area, the Wulff parameters minimize the edge energy, uniquely. -/
theorem clippedRectangle_wulff_minimizes
    {a b c u v d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b)
    (hd : 0 ≤ d) (hdu : d ≤ u) (hdv : d ≤ v)
    (hArea : clippedRectangleArea u v d = clippedRectangleArea a b c) :
    clippedRectangleEnergy a b c a b c ≤ clippedRectangleEnergy a b c u v d ∧
      (clippedRectangleEnergy a b c u v d = clippedRectangleEnergy a b c a b c ↔
        u = a ∧ v = b ∧ d = c) := by
  sorry

end Coelestis.Surface
