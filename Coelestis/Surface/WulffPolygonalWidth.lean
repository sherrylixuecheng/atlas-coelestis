import Coelestis.Surface.WulffRectangularWidth
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-!
# SF-09 · Rectangular anisotropy for a planar polygonal boundary walk

For positive paired tensions `a,b`, the tension at unit normal `(nx,ny)`
is `(a |nx| + b |ny|) / 2`, the support function of a centered rectangle
of width `a` and height `b`. Multiplying by segment length gives
`(a |dy| + b |dx|) / 2`. A closed walk reaching the stated limits of
each coordinate has total absolute displacement at least twice each span.
The two arcs between the reaching vertices give this bound by telescoping.

For a closed region contained in the corresponding rectangle, the bound
gives a sharp relation between its Lebesgue area and the walk energy, with
equality forcing the balanced filled rectangle. For the boundary-energy
interpretation the walk must trace the region boundary once. The comparison
uses only the enclosing rectangle, closure of the walk and attainment of
the coordinate limits. This treats rectangular support anisotropy in the
plane. It does not construct a walk from a given boundary or treat
arbitrary anisotropies.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Finset Set MeasureTheory

namespace Coelestis.Surface

/-- Sum of rectangular-support tension times length over the listed segments. -/
noncomputable def rectangularPolygonalEnergy (a b : ℝ) (p : ℕ → ℝ × ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ range n,
    (a * |(p (k + 1)).2 - (p k).2| + b * |(p (k + 1)).1 - (p k).1|)) / 2

private theorem twice_abs_sub_le_closed_variation_of_le
    (f : ℕ → ℝ) {i j n : ℕ} (hij : i ≤ j) (hjn : j ≤ n) (hClosed : f n = f 0) :
    2 * |f j - f i| ≤ ∑ k ∈ range n, |f (k + 1) - f k| := by
  let d : ℕ → ℝ := fun k => f (k + 1) - f k
  have hSubset : Finset.Ico i j ⊆ range n := by
    intro k hk
    exact mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le hjn)
  have hArc : ∑ k ∈ Finset.Ico i j, d k = f j - f i := Finset.sum_Ico_sub f hij
  have hTotal : ∑ k ∈ range n, d k = 0 := by
    change (∑ k ∈ range n, (f (k + 1) - f k)) = 0
    rw [Finset.sum_range_sub, hClosed, sub_self]
  have hOtherArc : ∑ k ∈ range n \ Finset.Ico i j, d k = -(f j - f i) := by
    rw [Finset.sum_sdiff_eq_sub hSubset, hTotal, hArc, zero_sub]
  have hFirst := Finset.abs_sum_le_sum_abs d (Finset.Ico i j)
  have hSecond := Finset.abs_sum_le_sum_abs d (range n \ Finset.Ico i j)
  rw [hArc] at hFirst
  rw [hOtherArc, abs_neg] at hSecond
  rw [← Finset.sum_sdiff hSubset]
  change 2 * |f j - f i| ≤
    (∑ k ∈ range n \ Finset.Ico i j, |d k|) + ∑ k ∈ Finset.Ico i j, |d k|
  linarith

private theorem twice_abs_sub_le_closed_variation
    (f : ℕ → ℝ) {i j n : ℕ} (hin : i ≤ n) (hjn : j ≤ n) (hClosed : f n = f 0) :
    2 * |f j - f i| ≤ ∑ k ∈ range n, |f (k + 1) - f k| := by
  rcases le_total i j with hij | hji
  · exact twice_abs_sub_le_closed_variation_of_le f hij hjn hClosed
  · rw [abs_sub_comm]
    exact twice_abs_sub_le_closed_variation_of_le f hji hin hClosed

/-- A closed polygonal walk reaching both limits of each projection pays for both spans. -/
theorem rectangularPolygonalEnergy_width_le
    {a b x₀ x₁ y₀ y₁ : ℝ} {p : ℕ → ℝ × ℝ} {n : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hClosed : p n = p 0)
    (hLeft : ∃ i ≤ n, (p i).1 = x₀) (hRight : ∃ i ≤ n, (p i).1 = x₁)
    (hBottom : ∃ i ≤ n, (p i).2 = y₀) (hTop : ∃ i ≤ n, (p i).2 = y₁) :
    b * (x₁ - x₀) + a * (y₁ - y₀) ≤ rectangularPolygonalEnergy a b p n := by
  obtain ⟨lx, hlx, hL⟩ := hLeft
  obtain ⟨rx, hrx, hR⟩ := hRight
  obtain ⟨by_, hby, hB⟩ := hBottom
  obtain ⟨ty, hty, hT⟩ := hTop
  have hHorizontal := twice_abs_sub_le_closed_variation (fun k => (p k).1) hlx hrx
    (congrArg Prod.fst hClosed)
  have hVertical := twice_abs_sub_le_closed_variation (fun k => (p k).2) hby hty
    (congrArg Prod.snd hClosed)
  rw [hL, hR] at hHorizontal
  rw [hB, hT] at hVertical
  have hX := mul_le_mul_of_nonneg_left (le_trans
    (mul_le_mul_of_nonneg_left (le_abs_self (x₁ - x₀)) (by norm_num : (0 : ℝ) ≤ 2))
    hHorizontal) hb
  have hY := mul_le_mul_of_nonneg_left (le_trans
    (mul_le_mul_of_nonneg_left (le_abs_self (y₁ - y₀)) (by norm_num : (0 : ℝ) ≤ 2))
    hVertical) ha
  unfold rectangularPolygonalEnergy
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

/-- Sharp area bound and necessary equality conditions for the polygonal energy. -/
theorem rectangularPolygonalEnergy_area_bound
    {K : Set (ℝ × ℝ)} {a b x₀ x₁ y₀ y₁ : ℝ} {p : ℕ → ℝ × ℝ} {n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : x₀ < x₁) (hy : y₀ < y₁)
    (hRegionClosed : IsClosed K) (hSubset : K ⊆ Icc x₀ x₁ ×ˢ Icc y₀ y₁)
    (hWalkClosed : p n = p 0)
    (hLeft : ∃ i ≤ n, (p i).1 = x₀) (hRight : ∃ i ≤ n, (p i).1 = x₁)
    (hBottom : ∃ i ≤ n, (p i).2 = y₀) (hTop : ∃ i ≤ n, (p i).2 = y₁) :
    4 * a * b * volume.real K ≤ rectangularPolygonalEnergy a b p n ^ 2 ∧
      (4 * a * b * volume.real K = rectangularPolygonalEnergy a b p n ^ 2 →
        K = Icc x₀ x₁ ×ˢ Icc y₀ y₁ ∧ b * (x₁ - x₀) = a * (y₁ - y₀)) := by
  have hWidth := rectangularPolygonalEnergy_width_le ha.le hb.le hWalkClosed
    hLeft hRight hBottom hTop
  have hCompare := rectangularWidthEnergy_area_bound ha hb hx hy hRegionClosed hSubset
  unfold rectangularWidthEnergy at hCompare
  have hWidthNonneg : 0 ≤ b * (x₁ - x₀) + a * (y₁ - y₀) :=
    add_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hx.le))
      (mul_nonneg ha.le (sub_nonneg.mpr hy.le))
  have hSquare := pow_le_pow_left₀ hWidthNonneg hWidth 2
  refine ⟨hCompare.1.trans hSquare, fun hEq => hCompare.2.mp ?_⟩
  exact le_antisymm hCompare.1 (hSquare.trans_eq hEq.symm)

end Coelestis.Surface
