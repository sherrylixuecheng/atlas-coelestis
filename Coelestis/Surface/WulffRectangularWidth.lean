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
  set rectangle := Icc x₀ x₁ ×ˢ Icc y₀ y₁ with hRectangle
  have hRectangleVolume : volume rectangle =
      ENNReal.ofReal (x₁ - x₀) * ENNReal.ofReal (y₁ - y₀) := by
    rw [hRectangle, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  have hFinite : volume rectangle ≠ ⊤ := by
    rw [hRectangleVolume]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hRectangleArea : volume.real rectangle = (x₁ - x₀) * (y₁ - y₀) := by
    rw [measureReal_def, hRectangleVolume, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hx.le), ENNReal.toReal_ofReal (sub_nonneg.mpr hy.le)]
  have hAreaBound : volume.real K ≤ (x₁ - x₀) * (y₁ - y₀) :=
    hRectangleArea ▸ measureReal_mono hSubset hFinite
  have hGap :
      rectangularWidthEnergy a b (x₁ - x₀) (y₁ - y₀) ^ 2 - 4 * a * b * volume.real K =
        (b * (x₁ - x₀) - a * (y₁ - y₀)) ^ 2 +
          4 * a * b * ((x₁ - x₀) * (y₁ - y₀) - volume.real K) := by
    unfold rectangularWidthEnergy
    ring
  have hWeight : 0 < 4 * a * b := by positivity
  have hAreaGap : 0 ≤ 4 * a * b * ((x₁ - x₀) * (y₁ - y₀) - volume.real K) :=
    mul_nonneg hWeight.le (sub_nonneg.mpr hAreaBound)
  refine ⟨?_, ?_⟩
  · linarith [sq_nonneg (b * (x₁ - x₀) - a * (y₁ - y₀))]
  · constructor
    · intro hEqual
      have hZero :
          (b * (x₁ - x₀) - a * (y₁ - y₀)) ^ 2 +
            4 * a * b * ((x₁ - x₀) * (y₁ - y₀) - volume.real K) = 0 := by
        rw [← hGap, hEqual, sub_self]
      have hBalanced : b * (x₁ - x₀) = a * (y₁ - y₀) := by
        have hSquare : (b * (x₁ - x₀) - a * (y₁ - y₀)) ^ 2 = 0 := by
          linarith [sq_nonneg (b * (x₁ - x₀) - a * (y₁ - y₀))]
        exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hSquare)
      have hArea : volume.real rectangle = volume.real K := by
        rw [hRectangleArea]
        have hProduct : 4 * a * b * ((x₁ - x₀) * (y₁ - y₀) - volume.real K) = 0 := by
          simpa [hBalanced] using hZero
        exact sub_eq_zero.mp ((mul_eq_zero.mp hProduct).resolve_left hWeight.ne')
      have hMissing : volume (rectangle \ K) = 0 := by
        apply (measureReal_eq_zero_iff (measure_ne_top_of_subset sdiff_subset hFinite)).mp
        rw [measureReal_sdiff hSubset hClosed.measurableSet hFinite, hArea, sub_self]
      have hInterior : Ioo x₀ x₁ ×ˢ Ioo y₀ y₁ ⊆ K := by
        intro p hp
        by_contra hpK
        have hOpen : IsOpen ((Ioo x₀ x₁ ×ˢ Ioo y₀ y₁) \ K) :=
          (isOpen_Ioo.prod isOpen_Ioo).sdiff hClosed
        have hPositive := hOpen.measure_pos (volume : Measure (ℝ × ℝ)) ⟨p, hp, hpK⟩
        have hIncluded : (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁) \ K ⊆ rectangle \ K :=
          sdiff_subset_sdiff_left (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
        exact hPositive.ne' (measure_mono_null hIncluded hMissing)
      have hFill := closure_minimal hInterior hClosed
      rw [closure_prod_eq, closure_Ioo hx.ne, closure_Ioo hy.ne] at hFill
      exact ⟨Subset.antisymm hSubset hFill, hBalanced⟩
    · rintro ⟨hFill, hBalanced⟩
      have hArea : volume.real K = (x₁ - x₀) * (y₁ - y₀) := hFill ▸ hRectangleArea
      rw [hBalanced, sub_self, zero_pow (by decide : 2 ≠ 0), hArea, sub_self, mul_zero,
        add_zero] at hGap
      rw [hArea]
      exact (sub_eq_zero.mp hGap).symm

end Coelestis.Surface
