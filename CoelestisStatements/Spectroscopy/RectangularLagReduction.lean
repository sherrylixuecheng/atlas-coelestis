import Mathlib
import CoelestisStatements.Spectroscopy.StationaryPeriodogram
import CoelestisStatements.Spectroscopy.DipoleWindowLimit

/-!
# SP-13 · Rectangular window reduces to triangular lag weight

Translate one time coordinate by the other and use Fubini. At fixed lag u,
the length of the overlap of the two observation intervals is max(0,T−|u|).
This gives the exact unnormalized triangular window used by the periodogram.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ComplexConjugate FourierTransform Topology

namespace Coelestis.Spectroscopy

/-- The two observations at s and u+s both lie in the rectangular window. -/
theorem rectangular_lag_overlap_volume (T u : ℝ) :
    volume.real {s : ℝ | s ∈ Icc 0 T ∧ u + s ∈ Icc 0 T} = max (T - |u|) 0 := by
  have hSet : {s : ℝ | s ∈ Icc 0 T ∧ u + s ∈ Icc 0 T} =
      Icc (max 0 (-u)) (min T (T - u)) := by
    ext s
    simp only [mem_setOf_eq, mem_Icc, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨hs0, hsT⟩, hsu0, hsuT⟩
      exact ⟨⟨hs0, by linarith⟩, hsT, by linarith⟩
    · rintro ⟨⟨hs0, hsu0⟩, hsT, hsuT⟩
      exact ⟨⟨hs0, hsT⟩, by linarith, by linarith⟩
  rw [hSet, Real.volume_real_Icc]
  rcases le_total 0 u with hu | hu
  · rw [max_eq_left (show -u ≤ 0 by linarith), min_eq_right (show T - u ≤ T by linarith), abs_of_nonneg hu, sub_zero]
  · rw [max_eq_right (show 0 ≤ -u by linarith), min_eq_left (show T ≤ T - u by linarith), abs_of_nonpos hu]

/-- The integral of a lag kernel over a rectangular observation window
is its integral against the triangular overlap length. -/
theorem rectangular_lag_integral (T : ℝ) (g : ℝ → ℂ)
    (hJoint : Integrable (fun p : ℝ × ℝ =>
      ({s : ℝ | s ∈ Icc 0 T ∧ p.2 + s ∈ Icc 0 T}).indicator (fun _ => g p.2) p.1)
      ((volume : Measure ℝ).prod volume)) :
    (∫ s in Icc 0 T, ∫ t in Icc 0 T, g (t - s)) =
      ∫ u : ℝ, (↑(max (T - |u|) 0) : ℂ) * g u := by
  let F (s u : ℝ) := ({x : ℝ | x ∈ Icc 0 T ∧ u + x ∈ Icc 0 T}).indicator (fun _ => g u) s
  have hShift (s : ℝ) : (∫ t in Icc 0 T, g (t - s)) =
      ∫ u, (Icc 0 T).indicator (fun t => g (t - s)) (u + s) := by
    rw [integral_add_right_eq_self, integral_indicator measurableSet_Icc]
  have hChange : (∫ s in Icc 0 T, ∫ t in Icc 0 T, g (t - s)) =
      ∫ s, ∫ u, F s u := by
    simp_rw [hShift, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with s
    by_cases hs : s ∈ Icc (0 : ℝ) T
    · rw [indicator_of_mem hs]
      apply integral_congr_ae
      filter_upwards with u
      by_cases hu : u + s ∈ Icc (0 : ℝ) T
      · rw [indicator_of_mem hu]
        change g (u + s - s) =
          ({x : ℝ | x ∈ Icc 0 T ∧ u + x ∈ Icc 0 T}).indicator (fun _ => g u) s
        rw [indicator_of_mem (show s ∈ {x : ℝ | x ∈ Icc 0 T ∧ u + x ∈ Icc 0 T}
          from ⟨hs, hu⟩), add_sub_cancel_right]
      · rw [indicator_of_notMem hu]
        symm
        exact indicator_of_notMem (fun h : s ∈ {x : ℝ | x ∈ Icc 0 T ∧ u + x ∈ Icc 0 T} => hu h.2) _
    · rw [indicator_of_notMem hs]
      symm
      refine integral_eq_zero_of_ae ?_
      filter_upwards with u
      exact indicator_of_notMem (fun h : s ∈ {x : ℝ | x ∈ Icc 0 T ∧ u + x ∈ Icc 0 T} => hs h.1) _
  rw [hChange, integral_integral_swap (f := F) hJoint]
  apply integral_congr_ae
  filter_upwards with u
  have hm : MeasurableSet {s : ℝ | s ∈ Icc 0 T ∧ u + s ∈ Icc 0 T} :=
    measurableSet_Icc.inter ((measurable_const.add measurable_id) measurableSet_Icc)
  rw [show (∫ s, F s u) = ∫ s, ({s : ℝ | s ∈ Icc 0 T ∧ u + s ∈ Icc 0 T}).indicator
      (fun _ => g u) s from rfl, integral_indicator_const _ hm, rectangular_lag_overlap_volume]
  rfl

/-- The expected finite-window periodogram has the triangular lag representation.
Integrability on the sheared domain follows from measure preservation rather
than adding a second joint integrability hypothesis. -/
theorem stationary_expected_periodogram_lag {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Ω → ℝ → ℂ) (C : ℝ → ℂ)
    (ν T : ℝ)
    (hJoint : Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole D ν p.1 p.2.1 * conj (demodulatedDipole D ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc 0 T)))))
    (hStationary : ∀ t s, (∫ ω, D ω t * conj (D ω s) ∂P) = C (t - s)) :
    (∫ ω, (↑(‖∫ t in Icc 0 T, demodulatedDipole D ν ω t‖ ^ 2) : ℂ) ∂P) =
      ∫ u : ℝ, (↑(max (T - |u|) 0) : ℂ) * (dipolePeriodogramPhase ν u * C u) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  let g (u : ℝ) := dipolePeriodogramPhase ν u * C u
  have hPhase (t s : ℝ) :
      dipolePeriodogramPhase ν t * conj (dipolePeriodogramPhase ν s) =
        dipolePeriodogramPhase ν (t - s) := by
    simp only [dipolePeriodogramPhase, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hKernel : Integrable (fun p : ℝ × ℝ => g (p.1 - p.2)) (μ.prod μ) := by
    refine hJoint.integral_prod_right.congr ?_
    filter_upwards with p
    simp only [demodulatedDipole, map_mul]
    have hReorder (ω : Ω) :
        dipolePeriodogramPhase ν p.1 * D ω p.1 *
            (conj (dipolePeriodogramPhase ν p.2) * conj (D ω p.2)) =
          (dipolePeriodogramPhase ν p.1 * conj (dipolePeriodogramPhase ν p.2)) *
            (D ω p.1 * conj (D ω p.2)) := by ring
    simp_rw [hReorder, hPhase, integral_const_mul, hStationary] <;> rfl
  have hRect : IntegrableOn (fun p : ℝ × ℝ => g (p.1 - p.2))
      (Icc 0 T ×ˢ Icc 0 T) ((volume : Measure ℝ).prod volume) := by
    simpa only [IntegrableOn, ← Measure.prod_restrict, μ] using hKernel
  have hMajor := hRect.integrable_indicator (measurableSet_Icc.prod measurableSet_Icc)
  have hShear : MeasurePreserving (fun p : ℝ × ℝ => (p.2 + p.1, p.1))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
    simpa [Function.comp_def, add_comm] using
      (MeasureTheory.Measure.measurePreserving_swap.comp
        (MeasureTheory.measurePreserving_prod_add (volume : Measure ℝ) volume))
  have hLag : Integrable (fun p : ℝ × ℝ =>
      ({s : ℝ | s ∈ Icc 0 T ∧ p.2 + s ∈ Icc 0 T}).indicator (fun _ => g p.2) p.1)
      ((volume : Measure ℝ).prod volume) := by
    refine (hShear.integrable_comp_of_integrable hMajor).congr ?_
    filter_upwards with p
    by_cases hp : p.1 ∈ Icc (0 : ℝ) T ∧ p.2 + p.1 ∈ Icc (0 : ℝ) T
    · change (Icc 0 T ×ˢ Icc 0 T).indicator (fun z : ℝ × ℝ => g (z.1 - z.2)) (p.2 + p.1, p.1) =
        ({s : ℝ | s ∈ Icc 0 T ∧ p.2 + s ∈ Icc 0 T}).indicator (fun _ => g p.2) p.1
      rw [indicator_of_mem (Set.mem_prod.mpr ⟨hp.2, hp.1⟩), indicator_of_mem
        (show p.1 ∈ {s : ℝ | s ∈ Icc 0 T ∧ p.2 + s ∈ Icc 0 T} from hp)]
      simp
    · have hNot : ¬ (p.2 + p.1, p.1) ∈ Icc (0 : ℝ) T ×ˢ Icc 0 T := by
        exact fun h => hp ⟨(Set.mem_prod.mp h).2, (Set.mem_prod.mp h).1⟩
      change (Icc 0 T ×ˢ Icc 0 T).indicator (fun z : ℝ × ℝ => g (z.1 - z.2)) (p.2 + p.1, p.1) =
        ({s : ℝ | s ∈ Icc 0 T ∧ p.2 + s ∈ Icc 0 T}).indicator (fun _ => g p.2) p.1
      rw [indicator_of_notMem hNot, indicator_of_notMem
        (show p.1 ∉ {s : ℝ | s ∈ Icc 0 T ∧ p.2 + s ∈ Icc 0 T} from hp)]
  rw [stationary_expected_periodogram P D C ν T hJoint hStationary]
  change (∫ p : ℝ × ℝ, g (p.1 - p.2) ∂(μ.prod μ)) =
    ∫ u, (↑(max (T - |u|) 0) : ℂ) * g u
  rw [integral_prod_symm _ hKernel]
  exact rectangular_lag_integral T g hLag

/-- Integrable stationary covariance gives the infinite-record Fourier spectrum
from normalized expected periodograms of durations n+1. -/
theorem stationary_expected_periodogram_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Ω → ℝ → ℂ) (C : ℝ → ℂ)
    (ν : ℝ) (hC : Integrable C)
    (hJoint : ∀ n : ℕ, Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole D ν p.1 p.2.1 * conj (demodulatedDipole D ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod
        (volume.restrict (Icc 0 ((n : ℝ) + 1))))))
    (hStationary : ∀ t s, (∫ ω, D ω t * conj (D ω s) ∂P) = C (t - s)) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖∫ t in Icc 0 ((n : ℝ) + 1), demodulatedDipole D ν ω t‖ ^ 2) : ℂ) ∂P))
      atTop (𝓝 (𝓕 C ν)) := by
  have hNormalize (n : ℕ) (u : ℝ) :
      ((n : ℝ) + 1)⁻¹ * max ((n : ℝ) + 1 - |u|) 0 = dipoleLagWindow n u := by
    have ht : 0 < (n : ℝ) + 1 := by positivity
    rw [dipoleLagWindow, mul_max_of_nonneg _ _ (inv_nonneg.mpr ht.le), mul_zero, max_comm]
    congr 1
    field_simp <;> ring
  have hEquiv (n : ℕ) :
      (((n : ℝ) + 1)⁻¹ : ℝ) •
          (∫ ω, (↑(‖∫ t in Icc 0 ((n : ℝ) + 1), demodulatedDipole D ν ω t‖ ^ 2) : ℂ) ∂P) =
        ∫ u, (dipoleLagWindow n u : ℂ) * (dipolePeriodogramPhase ν u * C u) := by
    rw [stationary_expected_periodogram_lag P D C ν _ (hJoint n) hStationary, ← integral_smul]
    apply integral_congr_ae
    filter_upwards with u
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, hNormalize]
  simpa only [hEquiv, dipolePeriodogramPhase] using dipole_lag_spectrum_limit hC ν

/-- The triangular overlap weight is nonnegative. -/
theorem rectangular_lag_overlap_volume_nonneg (T u : ℝ) :
    0 ≤ volume.real {s : ℝ | s ∈ Icc 0 T ∧ u + s ∈ Icc 0 T} := by
  rw [rectangular_lag_overlap_volume]
  positivity

end Coelestis.Spectroscopy
