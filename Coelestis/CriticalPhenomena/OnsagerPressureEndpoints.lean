import Coelestis.CriticalPhenomena.OnsagerIsingLimit

/-!
# CP-05 · The temperature endpoints of the Onsager pressure formula

The isotropic square-lattice pressure is expressed in the variable
s = sinh(2K), for positive reduced coupling K. At the high-temperature
endpoint the logarithmic prefactor and the dispersion both have singular
terms. Bounding the cosine by one and rearranging the endpoint logarithms
shows that these terms cancel, leaving log 2. The same formula has an
exact s ↦ 1/s relation. It gives the zero-temperature normalization
P(K) − 2K → 0.

The pressure here is the closed Onsager formula. Identification with
the thermodynamic limit of the square-lattice Gibbs model is separate.
Source: Onsager (1944), DOI 10.1103/PhysRev.65.117.
Catalogue id: CP-05. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open Filter MeasureTheory Set
open scoped Topology

/-- The isotropic Onsager pressure expression in the reduced coupling K. -/
noncomputable def onsagerPressureFormula (K : ℝ) : ℝ :=
  Real.log (2 * Real.sinh (2 * K)) / 2 +
    (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, onsagerDispersion K t


private noncomputable def pressureAtSinh (s : ℝ) : ℝ :=
  Real.log (2 * s) / 2 +
    (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, Real.arcosh (s + 1 / s - Real.cos (2 * Real.pi * t))

private noncomputable def pressureEndpoint (r s : ℝ) : ℝ :=
  Real.log (2 * s) / 2 + Real.arcosh (s + 1 / s + r) / 2

private theorem sinhParameter_sum_bound {s : ℝ} (hs : 0 < s) : 2 ≤ s + 1 / s := by
  have h : (s - 1) ^ 2 / s = s + 1 / s - 2 := by field_simp [hs.ne'] <;> ring
  linarith only [h, div_nonneg (sq_nonneg (s - 1)) hs.le]

private theorem pressureEndpoint_tendsto (r : ℝ) (hr : -1 ≤ r) :
    Tendsto (pressureEndpoint r) (𝓝[>] (0 : ℝ)) (𝓝 (Real.log 2)) := by
  let B : ℝ → ℝ := fun s => 1 + s ^ 2 + r * s
  let G : ℝ → ℝ := fun s => 2 * (B s + Real.sqrt ((B s) ^ 2 - s ^ 2))
  have hG : Continuous G := by dsimp [G, B]; fun_prop
  have hG0 : G 0 = 4 := by norm_num [G, B]
  have hLog : ContinuousAt (fun s : ℝ => Real.log (G s) / 2) 0 :=
    ((Real.continuousAt_log (by rw [hG0]; norm_num)).comp hG.continuousAt).div_const _
  have hLog0 : Real.log (G 0) / 2 = Real.log 2 := by
    rw [hG0, show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hLim := hLog.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  change Tendsto (fun s : ℝ => Real.log (G s) / 2) (𝓝[>] (0 : ℝ))
    (𝓝 (Real.log (G 0) / 2)) at hLim
  rw [hLog0] at hLim
  apply hLim.congr'
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  let Y := s + 1 / s + r
  have hY : 1 ≤ Y := by dsimp [Y]; linarith only [sinhParameter_sum_bound hs, hr]
  have hB : B s = s * Y := by dsimp [B, Y]; field_simp [hs.ne'] <;> ring
  have hSq : (B s) ^ 2 - s ^ 2 = s ^ 2 * (Y ^ 2 - 1) := by rw [hB]; ring
  have hRoot : Real.sqrt ((B s) ^ 2 - s ^ 2) = s * Real.sqrt (Y ^ 2 - 1) := by
    rw [hSq, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  unfold pressureEndpoint Real.arcosh
  change Real.log (G s) / 2 = Real.log (2 * s) / 2 + Real.log (Y + Real.sqrt (Y ^ 2 - 1)) / 2
  rw [← add_div, ← Real.log_mul (by positivity : 2 * s ≠ 0)
    (by positivity [zero_lt_one.trans_le hY] : Y + Real.sqrt (Y ^ 2 - 1) ≠ 0)]
  congr 2
  dsimp only [G]
  rw [hRoot, hB]
  ring

private theorem pressureAtSinh_tendsto_zero :
    Tendsto pressureAtSinh (𝓝[>] (0 : ℝ)) (𝓝 (Real.log 2)) := by
  have hLower (s : ℝ) (hs : 0 < s) : pressureEndpoint (-1) s ≤ pressureAtSinh s := by
    have hArg (t : ℝ) : 1 ≤ s + 1 / s - Real.cos (2 * Real.pi * t) := by
      linarith [sinhParameter_sum_bound hs, Real.cos_le_one (2 * Real.pi * t)]
    have hCont : Continuous (fun t : ℝ => Real.arcosh (s + 1 / s - Real.cos (2 * Real.pi * t))) :=
      Real.continuousOn_arcosh.comp_continuous (by fun_prop) hArg
    have hI := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (intervalIntegrable_const (c := Real.arcosh (s + 1 / s + (-1))))
      (hCont.intervalIntegrable 0 1) (fun t _ =>
        (Real.arcosh_le_arcosh (by linarith [sinhParameter_sum_bound hs])
          (zero_lt_one.trans_le (hArg t))).mpr (by linarith [Real.cos_le_one (2 * Real.pi * t)]))
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hI
    unfold pressureEndpoint pressureAtSinh
    linarith only [hI]
  have hUpper (s : ℝ) (hs : 0 < s) : pressureAtSinh s ≤ pressureEndpoint 1 s := by
    have hArg (t : ℝ) : 1 ≤ s + 1 / s - Real.cos (2 * Real.pi * t) := by
      linarith [sinhParameter_sum_bound hs, Real.cos_le_one (2 * Real.pi * t)]
    have hCont : Continuous (fun t : ℝ => Real.arcosh (s + 1 / s - Real.cos (2 * Real.pi * t))) :=
      Real.continuousOn_arcosh.comp_continuous (by fun_prop) hArg
    have hI := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hCont.intervalIntegrable 0 1) (intervalIntegrable_const (c := Real.arcosh (s + 1 / s + 1)))
      (fun t _ => (Real.arcosh_le_arcosh (zero_lt_one.trans_le (hArg t))
        (by linarith [sinhParameter_sum_bound hs])).mpr (by linarith [Real.neg_one_le_cos (2 * Real.pi * t)]))
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hI
    unfold pressureEndpoint pressureAtSinh
    linarith only [hI]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (pressureEndpoint_tendsto (-1) le_rfl) (pressureEndpoint_tendsto 1 (by norm_num))
    (Filter.Eventually.mono (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
      fun s hs => hLower s hs)
    (Filter.Eventually.mono (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
      fun s hs => hUpper s hs)

/-- In the high-temperature limit the pressure tends to the single-spin entropy. -/
theorem onsager_pressure_high_temperature :
    Tendsto onsagerPressureFormula (𝓝[>] (0 : ℝ)) (𝓝 (Real.log 2)) := by
  have hS : Tendsto (fun K : ℝ => Real.sinh (2 * K)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Continuous (fun K : ℝ => Real.sinh (2 * K)) := by fun_prop
    simpa only [mul_zero, Real.sinh_zero] using
      (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hSRight : Tendsto (fun K : ℝ => Real.sinh (2 * K))
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hS
    filter_upwards [self_mem_nhdsWithin] with K (hK : 0 < K)
    exact Real.sinh_pos_iff.mpr (by positivity)
  exact pressureAtSinh_tendsto_zero.comp hSRight

/-- At low temperature the pressure differs from the ground-state contribution by a vanishing term. -/
theorem onsager_pressure_low_temperature :
    Tendsto (fun K : ℝ => onsagerPressureFormula K - 2 * K) atTop (𝓝 0) := by
  let s : ℝ → ℝ := fun K => Real.sinh (2 * K)
  have hExpNeg (c : ℝ) (hc : 0 < c) : Tendsto (fun K : ℝ => Real.exp (-c * K)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hc)).2 tendsto_id)
  have hFactor (K : ℝ) : s K = Real.exp (2 * K) * ((1 - Real.exp (-4 * K)) / 2) := by
    have he : Real.exp (2 * K) * Real.exp (-4 * K) = Real.exp (-(2 * K)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp [s]
    rw [Real.sinh_eq, ← mul_div_assoc, mul_sub, he, mul_one]
  have hKPos : ∀ᶠ K : ℝ in atTop, 0 < K := eventually_gt_atTop 0
  have hD : Tendsto (fun K : ℝ => (1 - Real.exp (-4 * K)) / 2) atTop (𝓝 (1 / 2)) := by
    simpa only [sub_zero] using ((hExpNeg 4 (by norm_num)).const_sub 1).div_const 2
  have hInv : Tendsto (fun K : ℝ => (s K)⁻¹) atTop (𝓝 0) := by
    have h := (hExpNeg 2 (by norm_num)).div hD (by norm_num)
    rw [zero_div] at h
    change Tendsto (fun K : ℝ => Real.exp (-2 * K) / ((1 - Real.exp (-4 * K)) / 2))
      atTop (𝓝 0) at h
    apply h.congr
    intro K
    rw [hFactor K, mul_inv, ← Real.exp_neg, div_eq_mul_inv]
    congr 2
    ring
  have hInvRight : Tendsto (fun K : ℝ => (s K)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hInv
    filter_upwards [hKPos] with K hK
    exact inv_pos.mpr (Real.sinh_pos_iff.mpr (by positivity : 0 < 2 * K))
  have hTemp : Tendsto (fun K : ℝ => Real.log ((1 - Real.exp (-4 * K)) / 2))
      atTop (𝓝 (Real.log (1 / 2))) :=
    (Real.continuousAt_log (by norm_num : (1 / 2 : ℝ) ≠ 0)).tendsto.comp hD
  have hSum := (pressureAtSinh_tendsto_zero.comp hInvRight).add hTemp
  have hZero : Real.log 2 + Real.log (1 / 2) = 0 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      Real.log_one]
  rw [hZero] at hSum
  apply hSum.congr'
  filter_upwards [hKPos] with K hK
  have hs : 0 < s K := Real.sinh_pos_iff.mpr (by positivity : 0 < 2 * K)
  have hDPos : 0 < (1 - Real.exp (-4 * K)) / 2 :=
    div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) two_pos
  have hDiff : Real.log (s K) - 2 * K = Real.log ((1 - Real.exp (-4 * K)) / 2) := by
    rw [hFactor K, Real.log_mul (Real.exp_pos _).ne' hDPos.ne', Real.log_exp]
    ring
  have hDual : pressureAtSinh (s K) = pressureAtSinh ((s K)⁻¹) + Real.log (s K) := by
    have hDisp (t : ℝ) : s K + 1 / s K - Real.cos (2 * Real.pi * t) =
        (s K)⁻¹ + 1 / (s K)⁻¹ - Real.cos (2 * Real.pi * t) := by simp [one_div, add_comm]
    unfold pressureAtSinh
    simp_rw [hDisp]
    rw [Real.log_mul two_ne_zero hs.ne', Real.log_mul two_ne_zero (inv_pos.mpr hs).ne', Real.log_inv]
    ring
  change pressureAtSinh ((s K)⁻¹) + Real.log ((1 - Real.exp (-4 * K)) / 2) =
    pressureAtSinh (s K) - 2 * K
  rw [← hDiff, hDual]
  ring

end Coelestis.CriticalPhenomena
