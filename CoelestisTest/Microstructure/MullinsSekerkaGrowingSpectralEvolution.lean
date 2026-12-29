import Coelestis.Microstructure.MullinsSekerkaGrowingSpectralEvolution

/-! MK-12 · A nonzero quadrupole decays along a varying subcritical sphere. -/

set_option autoImplicit false

open MeasureTheory Set SphericalHarmonics
open scoped Topology

namespace Coelestis.Microstructure

open private runningRate_continuousOn from Coelestis.Microstructure.MullinsSekerkaGrowingSpectralEvolution

/-- With prescribed radius increasing from one to two, positive mobility
and capillarity, the quadrupole strictly contracts over the unit interval. -/
example : (∃ (V : L2S2 →L[ℝ] L2S2) (u : sectorL2 2), u ≠ 0 ∧ ‖V (u : L2S2)‖ < ‖(u : L2S2)‖) ∧
    deriv (fun t => Real.exp (mullinsSekerkaIntegratedSpectralRate 3 1 1 (fun v => 1 + v) 2 0 t))
      (1 / 2) < 0 := by
  let R := fun v : ℝ => 1 + v
  let s : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let t : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hst : s ≤ t := by change (0 : ℝ) ≤ 1; norm_num
  have hR : ContinuousOn R (Icc 0 1) := (continuous_const.add continuous_id).continuousOn
  have hPos (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : 0 < R v := by
    have hv₀ := hv.1
    unfold R
    linarith
  have hDrive (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : 0 < 3 * R v - 2 * 1 := by
    have hv₀ := hv.1
    unfold R
    linarith
  obtain ⟨U, _, _, _, _, hShape⟩ :=
    mullinsSekerka_growing_spectral_evolution 3 1 1 0 1 R (by norm_num) one_pos zero_le_one hR hDrive
  have hRateNeg (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      mullinsSekerkaSpectralRate 3 1 (R v) 1 2 ≤ -1 := by
    have hRmax : R v ≤ 2 := by
      have hv₁ := hv.2
      unfold R
      linarith
    have hCube : (R v) ^ 3 ≤ 8 := by
      calc
        _ ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (hPos v hv).le hRmax 3
        _ = _ := by norm_num
    have hRel : 3 * R v - 14 ≤ -(R v) ^ 3 := by linarith only [hRmax, hCube]
    rw [mullinsSekerkaSpectralRate, ite_eq_left (by decide : (2 : ℕ) ≤ 2),
      mullinsSekerkaModeGrowth_factor _ _ _ _ _ (hPos v hv)]
    norm_num [mullinsSekerkaModeFactor]
    rw [show ((R v) ^ 3)⁻¹ * (3 * R v - 14) = (3 * R v - 14) / (R v) ^ 3 by ring]
    exact (div_le_iff₀ (pow_pos (hPos v hv) 3)).mpr (by simpa using hRel)
  have hIntegrated : mullinsSekerkaIntegratedSpectralRate 3 1 1 R 2 s t ≤ -1 := by
    have hRateCont := runningRate_continuousOn 3 1 1 R hR hPos 2
    have hInt : IntervalIntegrable (fun v => mullinsSekerkaSpectralRate 3 1 (R v) 1 2) volume 0 1 :=
      hRateCont.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
    have h := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => (-1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1) hInt intervalIntegrable_const hRateNeg
    simpa [mullinsSekerkaIntegratedSpectralRate, s, t] using h
  have hInstantaneous : deriv (fun t => Real.exp (mullinsSekerkaIntegratedSpectralRate 3 1 1 R 2 0 t))
      (1 / 2) < 0 := by
    rw [(mullinsSekerka_growing_spectral_multiplier_hasDerivAt 3 1 1 0 1 R hR hPos 2 0 (1 / 2)
      (by norm_num) (by norm_num) (by norm_num)).deriv]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) ((hRateNeg (1 / 2) (by norm_num)).trans_lt (by norm_num))
  refine ⟨?_, hInstantaneous⟩
  let P := mullinsSekerkaSectoralPolynomial 1
  have hP : P ∈ harmonicHomogeneousSubmodule 2 := mullinsSekerka_sectoral_harmonicHomogeneous 1
  let u : sectorL2 2 :=
    ⟨continuousToLp (restrictToSphere P), continuousToLp_mem_sectorL2 (restrict_mem_sector hP)⟩
  have hu : u ≠ 0 := by
    intro hZero
    have hLp : continuousToLp (restrictToSphere P) = continuousToLp 0 := by
      simpa [u] using congrArg (fun v : sectorL2 2 => (v : L2S2)) hZero
    have hRest := ContinuousMap.toLp_injective rotationMeasure hLp
    let e₀ : S2 := ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp [PiLp.norm_single]⟩
    have hAt : restrictToSphere P e₀ = 1 := by
      rw [restrictToSphere_apply, mullinsSekerka_sectoral_polynomial_eval]
      simp [e₀, EuclideanSpace.single, mullinsSekerkaSectoralCartesian]
    rw [hRest] at hAt
    norm_num at hAt
  refine ⟨U s t hst, u, hu, ?_⟩
  rw [hShape s t hst 2 u, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  have hSmall : Real.exp (mullinsSekerkaIntegratedSpectralRate 3 1 1 R 2 s t) < 1 := by
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (hIntegrated.trans_lt (by norm_num : (-1 : ℝ) < 0))
  have hAmbient : (u : L2S2) ≠ 0 := by
    intro hZero
    apply hu
    apply Subtype.ext
    exact hZero
  simpa only [one_mul] using mul_lt_mul_of_pos_right hSmall (norm_pos_iff.mpr hAmbient)

end Coelestis.Microstructure
