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
  change (_ ∧ _ ∧ _ ∧ _ ∧ _) ↔
    (0 ≤ east - x ∧ east - x ≤ east + west ∧
      0 ≤ north - y ∧ north - y ≤ north + south ∧
      east + north - diagonal ≤ (east - x) + (north - y))
  constructor
  · rintro ⟨hx₁, hx₂, hy₁, hy₂, hxy⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hx₁, hx₂, hy₁, hy₂, hxy⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The reduced energy agrees with the five tension-weighted edge lengths.
The diagonal edge has length `√2 * d`, hence its contribution is `diagonal * d`. -/
theorem clippedRectangle_weighted_edges (east west north south diagonal u v d : ℝ) :
    east * (v - d) + west * v + north * (u - d) + south * u + diagonal * d =
      clippedRectangleEnergy (east + west) (north + south) (east + north - diagonal) u v d := by
  unfold clippedRectangleEnergy
  ring

/-- Minkowski addition adds the widths, heights and clipping lengths. -/
theorem clippedRectangle_minkowski_add
    {u₁ v₁ d₁ u₂ v₂ d₂ : ℝ}
    (hd₁ : 0 ≤ d₁) (hu₁ : d₁ ≤ u₁) (hv₁ : d₁ ≤ v₁)
    (hd₂ : 0 ≤ d₂) (hu₂ : d₂ ≤ u₂) (hv₂ : d₂ ≤ v₂) :
    clippedRectangle u₁ v₁ d₁ + clippedRectangle u₂ v₂ d₂ =
      clippedRectangle (u₁ + u₂) (v₁ + v₂) (d₁ + d₂) := by
  ext p
  constructor
  · intro h
    obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := Set.mem_add.mp h
    obtain ⟨hx₁, hxu₁, hy₁, hyv₁, hxy₁⟩ := hp₁
    obtain ⟨hx₂, hxu₂, hy₂, hyv₂, hxy₂⟩ := hp₂
    exact ⟨add_nonneg hx₁ hx₂, add_le_add hxu₁ hxu₂, add_nonneg hy₁ hy₂,
      add_le_add hyv₁ hyv₂, by change d₁ + d₂ ≤ (p₁.1 + p₂.1) + (p₁.2 + p₂.2); linarith⟩
  · rintro ⟨hx, hxu, hy, hyv, hxy⟩
    let loX := max 0 (p.1 - u₂)
    let loY := max 0 (p.2 - v₂)
    let hiX := min u₁ p.1
    let hiY := min v₁ p.2
    have hX : loX ≤ hiX := by
      exact le_min (max_le (hd₁.trans hu₁) (by linarith))
        (max_le hx (by linarith [hd₂.trans hu₂]))
    have hY : loY ≤ hiY := by
      exact le_min (max_le (hd₁.trans hv₁) (by linarith))
        (max_le hy (by linarith [hd₂.trans hv₂]))
    have hUpper : d₁ ≤ hiX + hiY := by
      dsimp [hiX, hiY]
      rw [min_def, min_def]
      split <;> split <;> linarith
    have hLower : loX + loY ≤ p.1 + p.2 - d₂ := by
      dsimp [loX, loY]
      rw [max_def, max_def]
      split <;> split <;> linarith
    let total := max d₁ (loX + loY)
    have htHi : total ≤ hiX + hiY := max_le hUpper (add_le_add hX hY)
    have htLo : total ≤ p.1 + p.2 - d₂ := max_le (by linarith) hLower
    let x₁ := max loX (total - hiY)
    let y₁ := total - x₁
    have hxLo : loX ≤ x₁ := le_max_left _ _
    have hxHi : x₁ ≤ hiX := max_le hX (by linarith)
    have hyHi : y₁ ≤ hiY := by
      have h : total - hiY ≤ x₁ := le_max_right _ _
      dsimp [y₁]
      linarith
    have hyLo : loY ≤ y₁ := by
      have ht : loX + loY ≤ total := le_max_right _ _
      have h : x₁ ≤ total - loY := max_le (by linarith) (by linarith)
      dsimp [y₁]
      linarith
    have hsum : x₁ + y₁ = total := by dsimp [y₁]; ring
    apply Set.mem_add.mpr
    refine ⟨(x₁, y₁), ?_, (p.1 - x₁, p.2 - y₁), ?_, ?_⟩
    · exact ⟨(le_max_left 0 (p.1 - u₂)).trans hxLo,
        hxHi.trans (min_le_left _ _), (le_max_left 0 (p.2 - v₂)).trans hyLo,
        hyHi.trans (min_le_left _ _), by rw [hsum]; exact le_max_left _ _⟩
    · have hx₂ := (le_max_right 0 (p.1 - u₂)).trans hxLo
      have hy₂ := (le_max_right 0 (p.2 - v₂)).trans hyLo
      change 0 ≤ p.1 - x₁ ∧ p.1 - x₁ ≤ u₂ ∧
        0 ≤ p.2 - y₁ ∧ p.2 - y₁ ≤ v₂ ∧ d₂ ≤ (p.1 - x₁) + (p.2 - y₁)
      exact ⟨sub_nonneg.mpr (hxHi.trans (min_le_right _ _)), by linarith,
        sub_nonneg.mpr (hyHi.trans (min_le_right _ _)), by linarith, by linarith⟩
    · apply Prod.ext <;> change _ + (_ - _) = _ <;> ring

/-- The edge energy is the first-order area coefficient of the Minkowski expansion. -/
theorem clippedRectangle_parallel_area (a b c u v d t : ℝ) :
    clippedRectangleArea (u + t * a) (v + t * b) (d + t * c) =
      clippedRectangleArea u v d + t * clippedRectangleEnergy a b c u v d +
        t ^ 2 * clippedRectangleArea a b c := by
  unfold clippedRectangleArea clippedRectangleEnergy
  ring

/-- At the Wulff area, the Wulff parameters minimize the edge energy, uniquely. -/
theorem clippedRectangle_wulff_minimizes
    {a b c u v d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b)
    (hd : 0 ≤ d) (hdu : d ≤ u) (hdv : d ≤ v)
    (hArea : clippedRectangleArea u v d = clippedRectangleArea a b c) :
    clippedRectangleEnergy a b c a b c ≤ clippedRectangleEnergy a b c u v d ∧
      (clippedRectangleEnergy a b c u v d = clippedRectangleEnergy a b c a b c ↔
        u = a ∧ v = b ∧ d = c) := by
  let q := 2 * (a * b) - c ^ 2
  have hq : 0 < q := by
    dsimp [q]
    nlinarith [mul_pos ha hb, mul_nonneg (sub_nonneg.mpr hca) hc,
      mul_nonneg (sub_nonneg.mpr hcb) ha.le]
  have hVol : 2 * (u * v) = q + d ^ 2 := by
    dsimp [q]
    unfold clippedRectangleArea at hArea
    linarith
  have hSquare :
      (b * u + a * v) ^ 2 - (q + c * d) ^ 2 =
        (b * u - a * v) ^ 2 + q * (c - d) ^ 2 := by
    calc
      _ = (b * u - a * v) ^ 2 + (2 * (a * b)) * (2 * (u * v)) -
          (q + c * d) ^ 2 := by ring
      _ = _ := by rw [hVol]; dsimp [q]; ring
  have hProductPos : 0 < u * v := by nlinarith [sq_nonneg d]
  have hu : 0 < u := by
    have huNonneg := hd.trans hdu
    by_contra! h
    have huZero := le_antisymm h huNonneg
    simp [huZero] at hProductPos
  have hv : 0 < v := by
    have hvNonneg := hd.trans hdv
    by_contra! h
    have hvZero := le_antisymm h hvNonneg
    simp [hvZero] at hProductPos
  have hPos : 0 < q + c * d := add_pos_of_pos_of_nonneg hq (mul_nonneg hc hd)
  have hSum : 0 < b * u + a * v := add_pos (mul_pos hb hu) (mul_pos ha hv)
  have hGap : q + c * d ≤ b * u + a * v := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (add_pos hPos hSum),
      sq_nonneg (b * u - a * v), mul_nonneg hq.le (sq_nonneg (c - d))]
  constructor
  · unfold clippedRectangleEnergy
    dsimp [q] at hGap
    nlinarith
  · constructor
    · intro hEnergy
      have hEq : b * u + a * v = q + c * d := by
        unfold clippedRectangleEnergy at hEnergy
        dsimp [q]
        nlinarith
      rw [hEq, sub_self] at hSquare
      have hCut : d = c := by
        by_contra h
        have hPosCut : 0 < (c - d) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h))
        linarith [mul_pos hq hPosCut, sq_nonneg (b * u - a * v)]
      have hRatio : b * u = a * v := by
        rw [hCut, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hSquare
        exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hSquare.symm)
      have hProduct : u * v = a * b := by
        rw [hCut] at hVol
        dsimp [q] at hVol
        linarith
      have hWidth : u = a := by
        have hWidthSquare : b * (u * u) = b * (a * a) := calc
          b * (u * u) = (b * u) * u := by ring
          _ = a * (u * v) := by rw [hRatio]; ring
          _ = b * (a * a) := by rw [hProduct]; ring
        exact (mul_self_inj_of_nonneg hu.le ha.le).mp
          ((mul_right_inj' (ne_of_gt hb)).mp hWidthSquare)
      have hHeight : v = b := by
        rw [hWidth] at hProduct
        exact (mul_right_inj' (ne_of_gt ha)).mp hProduct
      exact ⟨hWidth, hHeight, hCut⟩
    · rintro ⟨rfl, rfl, rfl⟩
      rfl

end Coelestis.Surface
