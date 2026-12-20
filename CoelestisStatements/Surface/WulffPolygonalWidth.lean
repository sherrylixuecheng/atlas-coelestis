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

/-- A closed polygonal walk reaching both limits of each projection pays for both spans. -/
theorem rectangularPolygonalEnergy_width_le
    {a b x₀ x₁ y₀ y₁ : ℝ} {p : ℕ → ℝ × ℝ} {n : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hClosed : p n = p 0)
    (hLeft : ∃ i ≤ n, (p i).1 = x₀) (hRight : ∃ i ≤ n, (p i).1 = x₁)
    (hBottom : ∃ i ≤ n, (p i).2 = y₀) (hTop : ∃ i ≤ n, (p i).2 = y₁) :
    b * (x₁ - x₀) + a * (y₁ - y₀) ≤ rectangularPolygonalEnergy a b p n := by
  sorry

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
  sorry

end Coelestis.Surface
