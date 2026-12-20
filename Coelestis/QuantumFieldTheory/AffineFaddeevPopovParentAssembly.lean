import Coelestis.QuantumFieldTheory.AffineFaddeevPopov
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure
namespace Coelestis.QuantumFieldTheory
/-- QF-27 parent assembly: affine slices are unique and the normalized insertion is unity. -/
theorem affine_faddeevPopov_parent_assembly
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [IsAddHaarMeasure μ] (L : V ≃ₗ[ℝ] V) (c : V) (w : V → ℝ)
    (hw : (∫ y, w y ∂μ) = 1) :
    (∃! g, L g + c = 0) ∧ |LinearMap.det L.toLinearMap| * (∫ g, w (L g + c) ∂μ) = 1 := by
  exact ⟨affine_faddeevPopov_unique_slice L c,
    affine_faddeevPopov_insertion μ L c w hw⟩
end Coelestis.QuantumFieldTheory
