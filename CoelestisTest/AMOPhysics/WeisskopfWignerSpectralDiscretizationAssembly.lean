import Coelestis.AMOPhysics.WeisskopfWignerSpectralDiscretizationAssembly
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! # AM-07 · A normalized nonatomic spectral law and its one-cell bath -/

set_option autoImplicit false

open Complex MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Coelestis.AMOPhysics

private noncomputable def bandMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • volume.restrict (Icc (-1 : ℝ) 1)

private def bandCell (_ : ℝ) : Fin 1 := 0

private def bandRepresentative (_ : Fin 1) : ℝ := 0

/-- Uniform spectral weight on [−1,1] has no atoms and total weight one.
The actual one-cell finite bath on the time interval [0,1/2] differs
from the normalized continuum amplitude by at most 2/9. -/
example : (∀ ω : ℝ, bandMeasure {ω} = 0) ∧ bandMeasure univ = 1 ∧
    ∃ c : ℝ → ℂ, Continuous c ∧ c 0 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) (1 / 2), ‖weisskopfWignerFiniteBathState
        bandRepresentative (weisskopfWignerSpectralCellCoupling bandMeasure bandCell) t none -
        c t‖ ≤ 2 / 9 := by
  have hMass : bandMeasure univ = 1 := by
    rw [bandMeasure, smul_apply, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, Real.volume_Icc]
    norm_num [smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hNoAtoms (ω : ℝ) : bandMeasure {ω} = 0 := by
    rw [bandMeasure, smul_apply, Measure.restrict_apply (measurableSet_singleton ω)]
    have h : volume (({ω} : Set ℝ) ∩ Icc (-1 : ℝ) 1) = 0 :=
      measure_mono_null inter_subset_left (by simp)
    rw [h, smul_zero]
  have : IsFiniteMeasure bandMeasure := ⟨by rw [hMass]; norm_num⟩
  have hB : bandMeasure.real univ = 1 := by simp [MeasureTheory.measureReal_def, hMass]
  have hMesh : ∀ᵐ ω ∂bandMeasure, |ω - bandRepresentative (bandCell ω)| ≤ 1 := by
    have hSupport : ∀ᵐ ω ∂bandMeasure, ω ∈ Icc (-1 : ℝ) 1 :=
      Measure.ae_smul_measure (ae_restrict_mem (μ := volume) measurableSet_Icc) (1 / 2 : ℝ≥0∞)
    filter_upwards [hSupport] with ω hω
    simpa [bandRepresentative] using (abs_le.mpr hω : |ω| ≤ 1)
  obtain ⟨c, hc, hc0, _, _, hCompare⟩ := weisskopfWigner_spectral_continuum_discretization
    bandMeasure (1 / 2) (by norm_num) (by rw [hB]; norm_num)
  refine ⟨hNoAtoms, hMass, c, hc, hc0, ?_⟩
  have h := hCompare bandCell bandRepresentative 1 (measurable_const) (by norm_num) hMesh
  norm_num [hB] at h
  exact fun t ht => h t ht.1 ht.2

end Coelestis.AMOPhysics
