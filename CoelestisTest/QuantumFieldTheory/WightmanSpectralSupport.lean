import Coelestis.QuantumFieldTheory.WightmanSpectralSupport

/-! QF-09 · A unit state has unit scalar spectral mass on the full space.

Known answers for the forward-cone set, and `wightman_forward_cone_iff` applied in
energy-momentum coordinates `ℝ × ℝ` with the dense family `univ ⊆ ℂ`. The PVM is
left arbitrary: no concrete joint PVM on `ℝ × ℝ` is constructed here (partial). -/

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

/-- Known answer: `(1, 1/2)` lies in the closed forward cone and `(0, 1)` does not. -/
example : ((1 : ℝ), (1 / 2 : ℝ)) ∈ {p : ℝ × ℝ | ‖p.2‖ ≤ p.1} ∧
    ((0 : ℝ), (1 : ℝ)) ∈ ({p : ℝ × ℝ | ‖p.2‖ ≤ p.1}ᶜ) := by
  constructor
  · show ‖(1 / 2 : ℝ)‖ ≤ 1
    norm_num
  · show ¬ ‖(1 : ℝ)‖ ≤ 0
    norm_num

/-- Witness: the dense-span hypothesis holds for `univ ⊆ ℂ`, so the forward-cone
criterion applies to every joint PVM on two-dimensional energy-momentum space. -/
example (P : ProjectionValuedMeasure (ℝ × ℝ) ℂ) :
    P ({p : ℝ × ℝ | ‖p.2‖ ≤ p.1}ᶜ) = 0 ↔
      ∀ v ∈ (univ : Set ℂ), (P.assoc v) ({p : ℝ × ℝ | ‖p.2‖ ≤ p.1}ᶜ) = 0 := by
  have hDense : Dense (Submodule.span ℂ (univ : Set ℂ) : Set ℂ) := by
    rw [Submodule.span_univ, Submodule.top_coe]
    exact dense_univ
  exact wightman_forward_cone_iff P univ hDense

end Coelestis.QuantumFieldTheory
