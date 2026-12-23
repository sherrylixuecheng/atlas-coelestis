import Mathlib

/-!
# QF-27 · Affine Faddeev–Popov transverse slice and determinant

On a finite-dimensional additive gauge orbit, an affine gauge condition
g ↦ c + Lg with invertible response L meets the zero slice in exactly one
point. Lebesgue–Haar change of variables gives the absolute determinant
factor directly, so a unit-integral gauge-coordinate weight inserts one.
The model assumes affine orbit coordinates and invertibility. Nonlinear
gauge slices, ghost integration and interacting path measures are separate.
-/

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure

namespace Coelestis.QuantumFieldTheory

/-- An affine gauge condition with invertible response crosses its zero slice exactly once. -/
theorem affine_faddeevPopov_unique_slice
    {V : Type*} [AddCommGroup V] [Module ℝ V] (L : V ≃ₗ[ℝ] V) (c : V) :
    ∃! g, L g + c = 0 := by
  sorry

/-- The determinant compensates for the true orbit Jacobian for any gauge-coordinate
weight, independently of the offset of the slice. -/
theorem affine_faddeevPopov_jacobian
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [IsAddHaarMeasure μ] (L : V ≃ₗ[ℝ] V) (c : V) (w : V → ℝ) :
    |LinearMap.det L.toLinearMap| * (∫ g, w (L g + c) ∂μ) = ∫ y, w y ∂μ := by
  sorry

/-- A normalized orbit weight gives the Faddeev–Popov insertion of unity. -/
theorem affine_faddeevPopov_insertion
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [IsAddHaarMeasure μ] (L : V ≃ₗ[ℝ] V) (c : V) (w : V → ℝ)
    (hw : (∫ y, w y ∂μ) = 1) :
    |LinearMap.det L.toLinearMap| * (∫ g, w (L g + c) ∂μ) = 1 := by
  sorry

theorem affine_faddeevPopov_zero_slice_at_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V] (L : V ≃ₗ[ℝ] V) :
    ∃! g, L g = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
