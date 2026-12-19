import Mathlib

/-!
# SF-09 · Anisotropic perimeter of finite lattice cell sets

Each occupied column contributes an exposed north and south edge,
even for disconnected competitors or competitors with holes. The rows
give the corresponding east and west counts. A competitor fits in the
product of its projections. Combining these estimates with the weighted
arithmetic–geometric mean inequality gives the sharp square of the
crystalline perimeter bound. Rectangles of the matching aspect ratio
attain it when their side lengths are integers.
-/

set_option autoImplicit false

namespace Coelestis.Surface

open Finset

/-- Cells whose neighbor in the vertical direction d is absent. -/
def wulffGridEdges (S : Finset (ℤ × ℤ)) (d : ℤ) : Finset (ℤ × ℤ) :=
  S.filter fun p => (p.1, p.2 + d) ∉ S

/-- Weighted number of exposed horizontal and vertical edges. -/
def wulffGridPerimeter (S : Finset (ℤ × ℤ)) (a b : ℝ) : ℝ :=
  a * ((wulffGridEdges S 1).card + ((wulffGridEdges S (-1)).card : ℝ)) +
  b * ((wulffGridEdges (S.image Prod.swap) 1).card +
    ((wulffGridEdges (S.image Prod.swap) (-1)).card : ℝ))

/-- A nonzero vertical displacement leaves an exposed cell in every column. -/
theorem wulff_grid_projection_le_edges (S : Finset (ℤ × ℤ)) (d : ℤ) (hd : d ≠ 0) :
    (S.image Prod.fst).card ≤ (wulffGridEdges S d).card := by
  sorry

/-- The weighted exposed-edge perimeter bounds the area of any finite cell set. -/
theorem wulff_grid_perimeter_bound (S : Finset (ℤ × ℤ)) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    16 * a * b * (S.card : ℝ) ≤ (wulffGridPerimeter S a b) ^ 2 := by
  sorry

end Coelestis.Surface
