import CoelestisStatements.QuantumFieldTheory.LSZStrongSpectralDensityRate

/-! A nonzero point-spectrum state and a known half-height of the continuum kernel. -/

set_option autoImplicit false
open MeasureTheory Set Hilbert6.Spectral
open scoped Classical ENNReal

namespace Coelestis.QuantumFieldTheory

-- At distance one regulator width, the kernel has half its on-shell squared modulus.
example : ‖lszShellKernel 1 2 3‖ ^ 2 = 1 / 2 := by
  rw [lsz_shell_norm_sq_lorentzian 1 2 3 (by norm_num)]
  norm_num

/-- Unit spectral atom at the energy 1, acting on the nonzero Hilbert space ℂ. -/
private noncomputable def shellPointPVM : ProjectionValuedMeasure ℝ ℂ where
  toFun S := if MeasurableSet S ∧ (1 : ℝ) ∈ S then 1 else 0
  isStarProjection' S := by
    split_ifs
    · exact IsStarProjection.one _
    · exact IsStarProjection.zero _
  notMeasurable' S hS := by simp [hS]
  univ' := by simp
  hasSum' E hE hDisj v := by
    have hU : MeasurableSet (⋃ j, E j) := MeasurableSet.iUnion hE
    by_cases hmem : (1 : ℝ) ∈ ⋃ j, E j
    · obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hmem
      have hterm : (fun j => (if MeasurableSet (E j) ∧ (1 : ℝ) ∈ E j then
          (1 : ℂ →L[ℂ] ℂ) else 0) v) = fun j => if j = j₀ then v else 0 := by
        funext j
        by_cases hj : j = j₀
        · subst j
          simp [hE j₀, hj₀]
        · have hnot : (1 : ℝ) ∉ E j := fun h => (hDisj hj).le_bot ⟨h, hj₀⟩
          simp [hj, hnot]
      simp only [hU, hmem, and_self, ite_true, one_apply_eq_self]
      rw [hterm]
      exact hasSum_ite_eq j₀ v
    · have hterm (j : ℕ) : (if MeasurableSet (E j) ∧ (1 : ℝ) ∈ E j then
          (1 : ℂ →L[ℂ] ℂ) else 0) v = 0 := by
        have hnot : (1 : ℝ) ∉ E j := fun h => hmem (mem_iUnion.mpr ⟨j, h⟩)
        simp [hnot]
      simp only [hmem, and_false, ite_false, zero_apply, hterm]
      exact hasSum_zero
  inter' E F hE hF := by
    by_cases h₁ : (1 : ℝ) ∈ E <;> by_cases h₂ : (1 : ℝ) ∈ F <;>
      simp [hE, hF, hE.inter hF, h₁, h₂]

-- The state 1 has no spectral mass off its atom and is preserved at width one.
example :
    shellPointPVM.integral (lszShellKernel 1 1) (1 : ℂ) = 1 := by
  have hOff : shellPointPVM (({(1 : ℝ)} : Set ℝ)ᶜ) = 0 := by
    simp [shellPointPVM]
  have hRestrict : (shellPointPVM.assoc (1 : ℂ)).restrict ({(1 : ℝ)} : Set ℝ)ᶜ = 0 := by
    apply Measure.restrict_eq_zero.mpr
    have hReal : (shellPointPVM.assoc (1 : ℂ) ({(1 : ℝ)} : Set ℝ)ᶜ).toReal = 0 := by
      rw [ProjectionValuedMeasure.assoc_apply _ _ (measurableSet_singleton (1 : ℝ)).compl, hOff]
      simp
    exact ((ENNReal.toReal_eq_zero_iff _).mp hReal).resolve_right (measure_ne_top _ _)
  have hDensity : (shellPointPVM.assoc (1 : ℂ)).restrict ({(1 : ℝ)} : Set ℝ)ᶜ ≤
      (0 : ℝ≥0∞) • volume := by simp [hRestrict]
  have h := lsz_pvm_shell_density_error shellPointPVM (1 : ℂ) 1 1 (by norm_num) 0 hDensity
  have hAtom : shellPointPVM {(1 : ℝ)} = 1 := by
    simp [shellPointPVM]
  rw [hAtom, one_apply_eq_self] at h
  have hZero : ‖shellPointPVM.integral (lszShellKernel 1 1) (1 : ℂ) - 1‖ ^ 2 ≤ 0 := by
    simpa using h
  have hNorm := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp
    (le_antisymm hZero (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hNorm)

end Coelestis.QuantumFieldTheory
