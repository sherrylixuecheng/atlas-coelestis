import Coelestis.AMOPhysics.WeisskopfWignerGlobalContinuumAssembly
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic

/-! # AM-07 · Exact one-cell agreement beyond the short-time window -/

set_option autoImplicit false

open Complex MeasureTheory Filter Set
open scoped Topology

namespace Coelestis.AMOPhysics

private noncomputable def atomicBathMeasure : Measure ℝ := Measure.dirac 0

private def atomicCell (_ : ℝ) : Fin 1 := 0

private def atomicRepresentative (_ : Fin 1) : ℝ := 0

/-- The normalized unit atom in the spectral measure matches its one-cell
finite bath exactly at time two. This time exceeds the original
short-window condition `B T² < 1` for mass one. -/
example :
    ∃ c : ℝ → ℂ, Continuous c ∧ c 0 = 1 ∧ deriv c 0 = 0 ∧
      weisskopfWignerFiniteBathState atomicRepresentative
        (weisskopfWignerSpectralCellCoupling atomicBathMeasure atomicCell) 2 none = c 2 := by
  have : IsFiniteMeasure atomicBathMeasure := by unfold atomicBathMeasure; infer_instance
  have hMass : atomicBathMeasure.real univ = 1 := by
    simp [atomicBathMeasure, MeasureTheory.measureReal_def]
  have hMesh : ∀ᵐ ω ∂atomicBathMeasure, |ω - atomicRepresentative (atomicCell ω)| ≤ 0 := by
    rw [atomicBathMeasure, ae_dirac_eq]
    simp [atomicRepresentative]
  obtain ⟨c, hc, hc0, hc'0, _, _, hApprox⟩ :=
    weisskopfWigner_global_spectral_continuum_discretization atomicBathMeasure
  refine ⟨c, hc, hc0, hc'0, ?_⟩
  have h := hApprox 2 (by norm_num) atomicCell atomicRepresentative 0 measurable_const
    le_rfl hMesh 2 ⟨by norm_num, le_rfl⟩
  norm_num [hMass] at h
  exact sub_eq_zero.mp h

end Coelestis.AMOPhysics
