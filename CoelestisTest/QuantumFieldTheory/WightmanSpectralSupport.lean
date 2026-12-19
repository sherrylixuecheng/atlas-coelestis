import Coelestis.QuantumFieldTheory.WightmanSpectralSupport

/-! QF-09 · A unit state has unit scalar spectral mass on the full space. -/

set_option autoImplicit false

open MeasureTheory Hilbert6.Spectral Hilbert6.Spectral.Unbounded Set

namespace Coelestis.QuantumFieldTheory

example (P : ProjectionValuedMeasure ℝ ℂ) : (P.assoc (1 : ℂ)) univ = 1 := by
  rw [assoc_apply_eq_norm_sq P 1 MeasurableSet.univ, P.apply_univ]
  simp

example (P : ProjectionValuedMeasure ℝ ℂ) :
    ¬ ∀ v ∈ (univ : Set ℂ), (P.assoc v) univ = 0 := by
  intro h
  have hOne := h (1 : ℂ) (mem_univ _)
  rw [assoc_apply_eq_norm_sq P 1 MeasurableSet.univ, P.apply_univ] at hOne
  simp at hOne

example (P : ProjectionValuedMeasure ℝ ℂ) : P ∅ = 0 := by
  have hDense : Dense (Submodule.span ℂ (univ : Set ℂ) : Set ℂ) := by
    rw [Submodule.span_univ, Submodule.top_coe]
    exact dense_univ
  exact (wightman_spectral_projection_iff P univ hDense ∅ MeasurableSet.empty).2
    (fun v _ => measure_empty)

end Coelestis.QuantumFieldTheory
