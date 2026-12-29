import Coelestis.Elasticity.EshelbyEllipsoidCoulombContinuity
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# EA-14 · Joint integrability for testing compact-source volume potentials

A translated locally integrable kernel can be paired with a continuous,
compactly supported test and integrated jointly over field and source
points. The measure-preserving shear `(x,y) ↦ (x-y,y)` fixes the
kernel and makes the compactly supported integrable majorant explicit.
This is the Fubini step needed when averaging the Kelvin dipole source
for the ellipsoidal inclusion of Eshelby (1957),
DOI 10.1098/rspa.1957.0133.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter LiebThirring MeasureTheory Metric Set

namespace Coelestis.Elasticity

/-- A locally integrable kernel times a compactly supported test is jointly integrable for a compact source. -/
theorem eshelby_compact_volume_kernel_test_integrable (K : Set Position) (hK : IsCompact K)
    (f φ : Position → ℝ) (hf : LocallyIntegrable f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (fun p : Position × Position => f (p.1 - p.2) * φ p.1)
      (volume.prod (volume.restrict K)) := by
  let β := (volume : Measure Position).restrict K
  have : IsFiniteMeasure β := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have hφS : IsCompact (tsupport φ) := hφc
  obtain ⟨R, hR⟩ := hφS.isBounded.subset_closedBall (0 : Position)
  obtain ⟨T, hT⟩ := hK.isBounded.subset_closedBall (0 : Position)
  let B := closedBall (0 : Position) (R + T)
  obtain ⟨C, hC⟩ := hφ.norm.bddAbove_range_of_hasCompactSupport hφc.norm
  let A (z : Position) := B.indicator (fun z => ‖f z‖) z
  have hA : Integrable A := (integrable_indicator_iff measurableSet_closedBall).mpr
    (hf.integrableOn_isCompact (isCompact_closedBall _ _)).norm
  have hA₀ (z : Position) : 0 ≤ A z := indicator_nonneg (fun _ _ => norm_nonneg _) _
  let Δ (p : Position × Position) := (p.1 - p.2, p.2)
  have hΔ : MeasurePreserving Δ (volume.prod β) (volume.prod β) := measurePreserving_sub_prod volume β
  have hJ : Integrable (fun p : Position × Position => C * A p.1) (volume.prod β) := by
    simpa only [mul_one] using (hA.const_mul C).mul_prod (integrable_const (1 : ℝ) (μ := β))
  have hJ' : Integrable (fun p : Position × Position => C * A (p.1 - p.2)) (volume.prod β) :=
    hΔ.integrable_comp_of_integrable hJ
  have hFst : QuasiMeasurePreserving Prod.fst (volume.prod β) (volume : Measure Position) :=
    Measure.quasiMeasurePreserving_fst
  have hSnd : QuasiMeasurePreserving Prod.snd ((volume : Measure Position).prod β) β :=
    Measure.quasiMeasurePreserving_snd
  have hFm : AEStronglyMeasurable (fun p : Position × Position => f (p.1 - p.2)) (volume.prod β) :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving (hFst.comp hΔ.quasiMeasurePreserving)
  refine hJ'.mono' (hFm.mul (hφ.comp continuous_fst).aestronglyMeasurable) ?_
  have hKae : ∀ᵐ p : Position × Position ∂(volume.prod β), p.2 ∈ K :=
    hSnd.ae (ae_restrict_mem hK.measurableSet)
  filter_upwards [hKae] with p hp
  have hCn : 0 ≤ C := (norm_nonneg (φ p.1)).trans (hC (mem_range_self p.1))
  by_cases hMem : p.1 ∈ tsupport φ
  · have h1 : ‖p.1‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hMem
    have h2 : ‖p.2‖ ≤ T := by simpa [mem_closedBall, dist_zero_right] using hT hp
    have hB : p.1 - p.2 ∈ B := by
      change p.1 - p.2 ∈ closedBall (0 : Position) (R + T)
      rw [mem_closedBall, dist_zero_right]
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    rw [norm_mul, show A (p.1 - p.2) = ‖f (p.1 - p.2)‖ from indicator_of_mem hB _]
    exact (mul_le_mul_of_nonneg_left (hC (mem_range_self p.1)) (norm_nonneg _)).trans_eq (mul_comm _ _)
  · have hz : φ p.1 = 0 := image_eq_zero_of_notMem_tsupport hMem
    rw [hz, mul_zero, norm_zero]
    exact mul_nonneg hCn (hA₀ _)

end Coelestis.Elasticity
