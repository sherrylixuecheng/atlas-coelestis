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
  apply card_le_card_of_surjOn Prod.fst
  intro x hx
  obtain ⟨p, hp, hpx⟩ := mem_image.mp hx
  let C := (S.filter fun q => q.1 = x).image Prod.snd
  have hne : C.Nonempty := ⟨p.2, mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, hpx⟩, rfl⟩⟩
  have hmem (y : ℤ) : y ∈ C ↔ (x, y) ∈ S := by
    constructor
    · intro hy
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.mp hy
      obtain ⟨huvS, hu⟩ := mem_filter.mp huv
      change u = x at hu
      subst u
      exact huvS
    · intro hy
      exact mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨hy, rfl⟩, rfl⟩
  by_cases hdPos : 0 < d
  · let y := C.max' hne
    refine ⟨(x, y), mem_filter.mpr ⟨(hmem y).mp (max'_mem C hne), ?_⟩, rfl⟩
    intro hNeighbor
    have hle : y + d ≤ y := le_max' C _ ((hmem (y + d)).mpr hNeighbor)
    omega
  · let y := C.min' hne
    refine ⟨(x, y), mem_filter.mpr ⟨(hmem y).mp (min'_mem C hne), ?_⟩, rfl⟩
    intro hNeighbor
    have hle : y ≤ y + d := min'_le C _ ((hmem (y + d)).mpr hNeighbor)
    omega

/-- The weighted exposed-edge perimeter bounds the area of any finite cell set. -/
theorem wulff_grid_perimeter_bound (S : Finset (ℤ × ℤ)) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    16 * a * b * (S.card : ℝ) ≤ (wulffGridPerimeter S a b) ^ 2 := by
  let X := S.image Prod.fst
  let Y := S.image Prod.snd
  have hAreaNat : S.card ≤ X.card * Y.card := by
    rw [← card_product]
    exact card_le_card fun p hp => mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  have hArea : (S.card : ℝ) ≤ (X.card : ℝ) * (Y.card : ℝ) := by exact_mod_cast hAreaNat
  have hSwap : ((S.image Prod.swap).image Prod.fst) = Y := by
    rw [image_image]
    rfl
  have hX (d : ℤ) (hd : d ≠ 0) : (X.card : ℝ) ≤ (wulffGridEdges S d).card := by
    exact_mod_cast wulff_grid_projection_le_edges S d hd
  have hY (d : ℤ) (hd : d ≠ 0) : (Y.card : ℝ) ≤ (wulffGridEdges (S.image Prod.swap) d).card := by
    rw [← hSwap]
    exact_mod_cast wulff_grid_projection_le_edges (S.image Prod.swap) d hd
  have hLinear : 2 * (a * (X.card : ℝ) + b * (Y.card : ℝ)) ≤ wulffGridPerimeter S a b := by
    unfold wulffGridPerimeter
    linarith only [mul_le_mul_of_nonneg_left (add_le_add (hX 1 (by norm_num))
      (hX (-1) (by norm_num))) ha,
      mul_le_mul_of_nonneg_left (add_le_add (hY 1 (by norm_num)) (hY (-1) (by norm_num))) hb]
  have hBase : 0 ≤ 2 * (a * (X.card : ℝ) + b * (Y.card : ℝ)) := by positivity
  have hSq : (2 * (a * (X.card : ℝ) + b * (Y.card : ℝ))) ^ 2 ≤
      (wulffGridPerimeter S a b) ^ 2 := pow_le_pow_left₀ hBase hLinear 2
  have hWeighted := mul_le_mul_of_nonneg_left hArea (show 0 ≤ 16 * a * b by positivity)
  nlinarith only [hSq, hWeighted, sq_nonneg (a * (X.card : ℝ) - b * (Y.card : ℝ))]

end Coelestis.Surface
