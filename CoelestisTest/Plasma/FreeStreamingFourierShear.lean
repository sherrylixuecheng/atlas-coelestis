import Coelestis.Plasma.FreeStreamingFourierShear

/-! # Nonzero compactly supported velocity data and the initial trace of free transport -/

set_option autoImplicit false

open Geometry MeasureTheory PeriodicBox
open LandauDamping.Limit
open Coelestis.Plasma

namespace CoelestisTest.Plasma

private noncomputable def bump (v : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  (max (1 - ‖v‖) 0 : ℝ)

example :
    ∃ g : X 1 → EuclideanSpace ℝ (Fin 1) → ℂ,
      (∀ v, PeriodicX2pi (fun x => g x v)) ∧
      Continuous (fun p : X 1 × EuclideanSpace ℝ (Fin 1) => g p.1 p.2) ∧
      Integrable (fun p : X 1 × EuclideanSpace ℝ (Fin 1) => g p.1 p.2)
        (physProdMeasure 1) ∧
      g 0 0 = 1 := by
  have hbump : Continuous bump := by
    unfold bump
    fun_prop
  have hsupp : HasCompactSupport bump := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hlarge
    exact hv (by simp [bump, max_eq_right (sub_nonpos.mpr hlarge.le)])
  have hint : Integrable bump := hbump.integrable_of_hasCompactSupport hsupp
  refine ⟨fun _ v => bump v, fun _ _ _ => rfl, hbump.comp continuous_snd, ?_, by simp [bump]⟩
  rw [physProdMeasure_def]
  simpa only [one_mul] using
    (integrable_const (c := (1 : ℂ)) (μ := CylinderFourier.Internal.TorusBox.boxMeasure 1)).mul_prod hint

example (g : X 1 → EuclideanSpace ℝ (Fin 1) → ℂ) (x : X 1)
    (v : EuclideanSpace ℝ (Fin 1)) : freeStreamingState g 0 x v = g x v := by
  simp [freeStreamingState]

end CoelestisTest.Plasma
