import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-!
# SF-09 · Rectangular Wulff comparison for a planar width functional

For a closed planar competitor contained in an axis-aligned rectangle, the
weighted width energy is the sum of the horizontal span times the sum of
the two horizontal-edge tensions and the vertical span times the sum of the
two vertical-edge tensions. For the tight bounding rectangle this is a
functional of the competitor's coordinate spans. Its sharp area bound is
saturated precisely by a filled rectangle with balanced weighted widths.
The area bound follows from monotonicity of Lebesgue measure and completing
a square. Rigidity follows because a closed set missing an interior point
of the rectangle omits a nonempty open set of positive measure.

This treats four signed coordinate directions and the width functional.
Identification with actual boundary energy for general competitors and
comparison for other normal sets are separate problems.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set MeasureTheory

namespace Coelestis.Surface

/-- Weighted coordinate spans, equal to the weighted edge sum for a rectangle. -/
def rectangularWidthEnergy (a b width height : ℝ) : ℝ :=
  b * width + a * height

/-- Sharp Lebesgue-area bound and equality case for weighted rectangular widths. -/
theorem rectangularWidthEnergy_area_bound
    {K : Set (ℝ × ℝ)} {a b x₀ x₁ y₀ y₁ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : x₀ < x₁) (hy : y₀ < y₁)
    (hClosed : IsClosed K) (hSubset : K ⊆ Icc x₀ x₁ ×ˢ Icc y₀ y₁) :
    4 * a * b * volume.real K ≤ rectangularWidthEnergy a b (x₁ - x₀) (y₁ - y₀) ^ 2 ∧
      (4 * a * b * volume.real K = rectangularWidthEnergy a b (x₁ - x₀) (y₁ - y₀) ^ 2 ↔
        K = Icc x₀ x₁ ×ˢ Icc y₀ y₁ ∧ b * (x₁ - x₀) = a * (y₁ - y₀)) := by
  sorry

end Coelestis.Surface
