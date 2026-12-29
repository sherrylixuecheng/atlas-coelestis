import Coelestis.Elasticity.HertzCompressionEnergy
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# EA-71 · Compression time of a supplied conservative Hertz trajectory

The dimensionless time integral has an integrable endpoint because its kernel
is dominated by the inverse square root of the remaining compression. Along
a supplied incoming branch, energy conservation fixes the speed as a function
of the approach. Composing the time integral with the normalized approach
and differentiating yields the elapsed time up to the supplied turning point.
This result treats the compressing branch. Existence of the trajectory,
restitution, and dissipation are separate.
-/

set_option autoImplicit false

open MeasureTheory Set
open ContinuumMechanics.Contact
open scoped Interval

namespace Coelestis.Elasticity

/-- Inverse dimensionless speed on the compression branch. -/
noncomputable def hertzCompressionTimeKernel (u : ℝ) : ℝ :=
  (Real.sqrt (1 - u ^ (5 / 2 : ℝ)))⁻¹

/-- The time kernel is integrable all the way to the turning point. -/
theorem hertz_compression_time_kernel_integrable :
    IntervalIntegrable hertzCompressionTimeKernel volume 0 1 := by
  have hPow : IntervalIntegrable (fun r : ℝ => r ^ (-(1 / 2) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hMajor : IntervalIntegrable (fun r : ℝ => (1 - r) ^ (-(1 / 2) : ℝ)) volume 0 1 := by
    simpa using (hPow.comp_sub_left 1 (by simp)).symm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hMajor ⊢
  apply hMajor.mono'
  · unfold hertzCompressionTimeKernel
    exact ((Real.continuous_sqrt.comp (continuous_const.sub
      (Real.continuous_rpow_const (by norm_num)))).measurable.inv).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rcases eq_or_lt_of_le hu.2 with hOne | hLess
    · simp [hOne, hertzCompressionTimeKernel]
    have hComparison := Real.rpow_le_self_of_le_one hu.1.le hu.2 (by norm_num : (1 : ℝ) ≤ 5 / 2)
    have hPos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.2 (sub_pos.2 hLess)
    have hSq : Real.sqrt (1 - u) ≤ Real.sqrt (1 - u ^ (5 / 2 : ℝ)) :=
      Real.sqrt_le_sqrt (sub_le_sub_left hComparison 1)
    rw [hertzCompressionTimeKernel, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Real.rpow_neg (sub_nonneg.2 hu.2), ← Real.sqrt_eq_rpow]
    exact (inv_le_inv₀ (hPos.trans_le hSq) hPos).2 hSq

/-- Integrating a supplied normalized incoming branch gives the universal
dimensionless compression time. -/
theorem hertz_normalized_compression_time (rate T : ℝ) (z : ℝ → ℝ) (hT : 0 < T)
    (hCont : ContinuousOn z (Icc 0 T))
    (hStart : z 0 = 0) (hTurn : z T = 1)
    (hBranch : ∀ t ∈ Ioo 0 T, z t ∈ Ico 0 1)
    (hDeriv : ∀ t ∈ Ioo 0 T, HasDerivAt z
      (rate * Real.sqrt (1 - z t ^ (5 / 2 : ℝ))) t) :
    rate * T = ∫ u in (0 : ℝ)..1, hertzCompressionTimeKernel u := by
  let F (s : ℝ) := ∫ u in (0 : ℝ)..s, hertzCompressionTimeKernel u
  have hF : ContinuousOn F (Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hertz_compression_time_kernel_integrable
      (show (0 : ℝ) ∈ [[0, 1]] from left_mem_uIcc)
    simpa only [uIcc_of_le zero_le_one] using h
  have hMap : MapsTo z (Icc 0 T) (Icc 0 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | hL
    · rw [← h, hStart]
      exact ⟨le_rfl, zero_le_one⟩
    rcases eq_or_lt_of_le ht.2 with h | hR
    · rw [h, hTurn]
      exact ⟨zero_le_one, le_rfl⟩
    exact ⟨(hBranch t ⟨hL, hR⟩).1, (hBranch t ⟨hL, hR⟩).2.le⟩
  have hDer (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt (F ∘ z) rate t := by
    have hz := hBranch t ht
    have hPos : 0 < Real.sqrt (1 - z t ^ (5 / 2 : ℝ)) :=
      Real.sqrt_pos.2 (sub_pos.2 (Real.rpow_lt_one hz.1 hz.2 (by norm_num)))
    have hPart : IntervalIntegrable hertzCompressionTimeKernel volume 0 (z t) :=
      hertz_compression_time_kernel_integrable.mono_set (by
        rw [uIcc_of_le hz.1, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_right hz.2.le)
    have hBase : Continuous (fun u : ℝ => Real.sqrt (1 - u ^ (5 / 2 : ℝ))) :=
      Real.continuous_sqrt.comp (continuous_const.sub (Real.continuous_rpow_const (by norm_num)))
    have hMeas : Measurable hertzCompressionTimeKernel := hBase.measurable.inv
    have hFDer : HasDerivAt F (hertzCompressionTimeKernel (z t)) (z t) :=
      intervalIntegral.integral_hasDerivAt_right hPart
        hMeas.aestronglyMeasurable.stronglyMeasurableAtFilter
        (hBase.continuousAt.inv₀ hPos.ne')
    convert hFDer.comp t (hDeriv t ht) using 1
    rw [hertzCompressionTimeKernel, mul_left_comm, inv_mul_cancel₀ hPos.ne', mul_one]
  have hTime := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    (hF.comp hCont hMap) hDer (continuous_const.intervalIntegrable 0 T)
  simpa [F, hStart, hTurn, mul_comm] using hTime

/-- For a positive-speed, conservative incoming Hertz trajectory, the time
to the prescribed turning point is the approach/speed scale times the
universal dimensionless integral. -/
theorem hertz_compression_time (R E M T : ℝ) (δ v : ℝ → ℝ)
    (hR : 0 < R) (hE : 0 < E) (hM : 0 < M) (hT : 0 < T)
    (hδ : ∀ t ∈ Icc 0 T, HasDerivAt δ (v t) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivAt v (-(hertzLoad R E (δ t)) / M) t)
    (hStart : δ 0 = 0) (hSpeed : 0 < v 0) (hTurn : v T = 0) (hIndent : 0 < δ T)
    (hBranch : ∀ t ∈ Ioo 0 T, δ t ∈ Ico 0 (δ T) ∧ 0 ≤ v t) :
    T = (δ T / v 0) * ∫ u in (0 : ℝ)..1, hertzCompressionTimeKernel u := by
  let D := δ T
  have hD : 0 < D := hIndent
  let z (t : ℝ) := δ t / D
  have hDpow : D ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
  have hK : M / 2 * (v 0) ^ 2 = hertzCompressionEnergy R E D := by
    have h := hertz_contact_energy_conserved R E M T δ v hM hδ hv T ⟨hT.le, le_rfl⟩
    rw [hTurn, hStart] at h
    simpa [D, hertzCompressionEnergy, Real.zero_rpow
      (show (5 / 2 : ℝ) ≠ 0 by norm_num)] using h.symm
  have hSpeedAt (t : ℝ) (ht : t ∈ Ioo 0 T) :
      v t = v 0 * Real.sqrt (1 - z t ^ (5 / 2 : ℝ)) := by
    have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hData := hBranch t ht
    have hRatio : (z t) ^ (5 / 2 : ℝ) = (δ t) ^ (5 / 2 : ℝ) / D ^ (5 / 2 : ℝ) := by
      unfold z
      rw [Real.div_rpow hData.1.1 hD.le]
    have hPotential : hertzCompressionEnergy R E (δ t) =
        hertzCompressionEnergy R E D * (z t) ^ (5 / 2 : ℝ) := by
      rw [hertzCompressionEnergy, hertzCompressionEnergy, hRatio]
      field_simp [hDpow]
    have h := hertz_contact_energy_conserved R E M T δ v hM hδ hv t ht'
    rw [hStart, hPotential, ← hK] at h
    have hConservation : M / 2 * (v t) ^ 2 +
        (M / 2 * (v 0) ^ 2) * (z t) ^ (5 / 2 : ℝ) = M / 2 * (v 0) ^ 2 := by
      simpa [hertzCompressionEnergy, Real.zero_rpow
        (show (5 / 2 : ℝ) ≠ 0 by norm_num)] using h
    have hSquared : (v t) ^ 2 = (v 0) ^ 2 * (1 - (z t) ^ (5 / 2 : ℝ)) := by
      apply mul_left_cancel₀ (show M / 2 ≠ 0 by positivity)
      linear_combination hConservation
    calc
      v t = Real.sqrt ((v t) ^ 2) := (Real.sqrt_sq hData.2).symm
      _ = v 0 * Real.sqrt (1 - z t ^ (5 / 2 : ℝ)) := by
        rw [hSquared, Real.sqrt_mul (sq_nonneg (v 0)), Real.sqrt_sq hSpeed.le]
  have hCont : ContinuousOn z (Icc 0 T) := by
    apply ContinuousOn.div_const
    exact fun t ht => (hδ t ht).continuousAt.continuousWithinAt
  have hNorm := hertz_normalized_compression_time (v 0 / D) T z hT hCont
    (by simp [z, hStart]) (by simp [z, D, hIndent.ne'])
    (fun t ht => ⟨div_nonneg (hBranch t ht).1.1 hD.le,
      (div_lt_one hD).2 (hBranch t ht).1.2⟩)
    (fun t ht => by
      have h := (hδ t (Ioo_subset_Icc_self ht)).div_const D
      convert h using 1
      rw [hSpeedAt t ht]
      ring)
  change T = (D / v 0) * _
  rw [← hNorm]
  field_simp [hSpeed.ne', hD.ne']

end Coelestis.Elasticity
