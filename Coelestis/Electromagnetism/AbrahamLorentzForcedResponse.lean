import Coelestis.Electromagnetism.AbrahamLorentz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-!
# Forced Abraham–Lorentz motion without runaway and preacceleration (EL-27)

In the nonrelativistic point-charge model with positive mass, vacuum permittivity, and
light speed, and nonzero charge, prescribe a continuous external force that vanishes
from a finite time `T` onwards. The terminal solution of the forced acceleration
equation is the exponentially weighted integral of the future force up to `T`.
It is a `C³` trajectory's acceleration and is unique among eventually bounded
accelerations. A nonzero pulse supported on `[0,1]` yields a nonzero acceleration
before the pulse. The calculation uses the nonrelativistic model as supplied.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ContDiff

namespace Coelestis.Electromagnetism

/-- The terminal acceleration in the forced equation `m a = F + K a'`. -/
noncomputable def abrahamLorentzTerminalAcceleration (K m T : ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (Real.exp ((m / K) * t) / K) •
    ∫ s in t..T, Real.exp (-((m / K) * s)) • F s

/-- A continuous scalar pulse, strictly positive inside its support `[0,1]`. -/
noncomputable def abrahamLorentzPulse (t : ℝ) : ℝ := max 0 (t * (1 - t))

private theorem terminalAcceleration_derivative {K m : ℝ}
    (T : ℝ) (F : ℝ → EuclideanSpace ℝ (Fin 3)) (hF : Continuous F) (t : ℝ) :
    HasDerivAt (abrahamLorentzTerminalAcceleration K m T F)
      ((m / K) • abrahamLorentzTerminalAcceleration K m T F t - K⁻¹ • F t) t := by
  let g (s : ℝ) := Real.exp (-((m / K) * s)) • F s
  have hg : Continuous g := by
    dsimp [g]
    fun_prop
  have hInt : HasDerivAt (fun s => ∫ u in s..T, g u) (-g t) t :=
    intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hArg : HasDerivAt (fun s : ℝ => (m / K) * s) (m / K) t := hasDerivAt_const_mul _
  have hExp : HasDerivAt (fun s : ℝ => Real.exp ((m / K) * s) / K)
      ((m / K) * (Real.exp ((m / K) * t) / K)) t := by
    convert hArg.exp.div_const K using 1
    ring
  have hCancel : (Real.exp ((m / K) * t) / K) * Real.exp (-((m / K) * t)) = K⁻¹ := by
    rw [div_eq_mul_inv, mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hProduct : HasDerivAt (abrahamLorentzTerminalAcceleration K m T F)
      ((Real.exp ((m / K) * t) / K) • (-g t) +
        ((m / K) * (Real.exp ((m / K) * t) / K)) • (∫ u in t..T, g u)) t :=
    hExp.smul hInt
  convert hProduct using 1
  change (m / K) • abrahamLorentzTerminalAcceleration K m T F t - K⁻¹ • F t =
    (Real.exp ((m / K) * t) / K) • (-g t) +
      ((m / K) * (Real.exp ((m / K) * t) / K)) • (∫ u in t..T, g u)
  simp only [g, abrahamLorentzTerminalAcceleration, smul_neg, smul_smul, hCancel]
  abel

private theorem acceleration_primitive {a : ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : ContDiff ℝ 1 a) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 3 x ∧ deriv (deriv x) = a := by
  let v (t : ℝ) := ∫ s in (0 : ℝ)..t, a s
  have hDV (t : ℝ) : HasDerivAt v (a t) t :=
    intervalIntegral.integral_hasDerivAt_right (ha.continuous.intervalIntegrable _ _)
      ha.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuous.continuousAt
  have hDerivV : deriv v = a := funext fun t => (hDV t).deriv
  have hV : ContDiff ℝ 2 v := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv, hDerivV]
    exact ⟨fun t => (hDV t).differentiableAt, by simp, ha⟩
  let x (t : ℝ) := ∫ s in (0 : ℝ)..t, v s
  have hDX (t : ℝ) : HasDerivAt x (v t) t :=
    intervalIntegral.integral_hasDerivAt_right (hV.continuous.intervalIntegrable _ _)
      hV.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hV.continuous.continuousAt
  have hDerivX : deriv x = v := funext fun t => (hDX t).deriv
  refine ⟨x, ?_, by rw [hDerivX, hDerivV]⟩
  rw [show (3 : ℕ∞ω) = 2 + 1 from rfl, contDiff_succ_iff_deriv, hDerivX]
  exact ⟨fun t => (hDX t).differentiableAt, by simp, hV⟩

/-- Existence of the terminal response, its exact forced
Abraham–Lorentz equation, and uniqueness among eventually bounded accelerations. -/
theorem abrahamLorentz_forced_no_runaway
    {q ε₀ c m : ℝ} (hCharge : q ≠ 0) (hPermittivity : 0 < ε₀)
    (hLightSpeed : 0 < c) (hMass : 0 < m)
    (T : ℝ) (F : ℝ → EuclideanSpace ℝ (Fin 3)) (hContinuous : Continuous F)
    (hCutoff : ∀ t ≥ T, F t = 0) :
    let a := abrahamLorentzTerminalAcceleration (radiationReactionCoeff q ε₀ c) m T F
    (∀ t ≥ T, a t = 0) ∧
      (∃ x : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 3 x ∧ deriv (deriv x) = a ∧
        ∀ t, m • deriv (deriv x) t = F t + radiationReactionForce q ε₀ c x t) ∧
      (∀ b : ℝ → EuclideanSpace ℝ (Fin 3), Differentiable ℝ b →
        (∀ t, m • b t = F t + radiationReactionCoeff q ε₀ c • deriv b t) →
        (∃ B M : ℝ, ∀ t ≥ B, ‖b t‖ ≤ M) → b = a) := by
  let K := radiationReactionCoeff q ε₀ c
  have hK : 0 < K := by
    dsimp [K, radiationReactionCoeff]
    exact div_pos (sq_pos_of_ne_zero hCharge) (by positivity)
  let a := abrahamLorentzTerminalAcceleration K m T F
  have hA (t : ℝ) : HasDerivAt a ((m / K) • a t - K⁻¹ • F t) t :=
    terminalAcceleration_derivative T F hContinuous t
  have hADiff : Differentiable ℝ a := fun t => (hA t).differentiableAt
  have hADeriv : deriv a = fun t => (m / K) • a t - K⁻¹ • F t :=
    funext fun t => (hA t).deriv
  have hASmooth : ContDiff ℝ 1 a := by
    rw [contDiff_one_iff_deriv, hADeriv]
    exact ⟨hADiff, (hADiff.continuous.const_smul (m / K)).sub
      (hContinuous.const_smul K⁻¹)⟩
  have hCoeff : K * (m / K) = m := by field_simp [hK.ne']
  have hABalance (t : ℝ) : m • a t = F t + K • deriv a t := by
    rw [hADeriv]
    change m • a t = F t + K • ((m / K) • a t - K⁻¹ • F t)
    rw [smul_sub, smul_smul, smul_smul, hCoeff, mul_inv_cancel₀ hK.ne', one_smul]
    abel
  have hAZero (t : ℝ) (ht : T ≤ t) : a t = 0 := by
    have hInt : (∫ s in t..T, Real.exp (-((m / K) * s)) • F s) = 0 := by
      calc
        _ = ∫ _ : ℝ in t..T, (0 : EuclideanSpace ℝ (Fin 3)) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_ge ht] at hs
          change Real.exp (-((m / K) * s)) • F s = 0
          rw [hCutoff s hs.1, smul_zero]
        _ = 0 := intervalIntegral.integral_zero
    change (Real.exp ((m / K) * t) / K) • (∫ s in t..T, Real.exp (-((m / K) * s)) • F s) = 0
    rw [hInt, smul_zero]
  refine ⟨hAZero, ?_, ?_⟩
  · obtain ⟨x, hXSmooth, hx⟩ := acceleration_primitive hASmooth
    refine ⟨x, hXSmooth, hx, fun t => ?_⟩
    rw [radiationReactionForce, hx]
    exact hABalance t
  · intro b hBDiff hBForce hBound
    obtain ⟨B, M, hM⟩ := hBound
    have hBDeriv (t : ℝ) : deriv b t = (m / K) • b t - K⁻¹ • F t := by
      have h := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => K⁻¹ • w) (hBForce t)
      change K⁻¹ • (m • b t) = K⁻¹ • (F t + K • deriv b t) at h
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hK.ne', one_smul,
        ← div_eq_inv_mul] at h
      rw [h]
      abel
    let d (t : ℝ) := b t - a t
    have hD (t : ℝ) : HasDerivAt d ((m / K) • d t) t := by
      have hd := (hBDiff t).hasDerivAt.sub (hA t)
      rw [hBDeriv t] at hd
      convert hd using 1
      dsimp [d]
      rw [smul_sub]
      abel
    have hDDiff : Differentiable ℝ d := fun t => (hD t).differentiableAt
    have hDDeriv : deriv d = fun t => (m / K) • d t := funext fun t => (hD t).deriv
    have hDSmooth : ContDiff ℝ 1 d := by
      rw [contDiff_one_iff_deriv, hDDeriv]
      exact ⟨hDDiff, hDDiff.continuous.const_smul (m / K)⟩
    obtain ⟨y, hYSmooth, hy⟩ := acceleration_primitive hDSmooth
    have hFree (t : ℝ) : m • deriv (deriv y) t = radiationReactionForce q ε₀ c y t := by
      rw [radiationReactionForce, hy, hDDeriv]
      change m • d t = K • ((m / K) • d t)
      rw [smul_smul, hCoeff]
    have hGrowing (t : ℝ) : d t = Real.exp (t / (K / m)) • d 0 := by
      simpa only [hy] using
        abrahamLorentz_runaway hK.ne' hMass.ne' hYSmooth hFree t
    have hZero : d 0 = 0 := by
      by_contra hNZ
      have hNorm : 0 < ‖d 0‖ := norm_pos_iff.mpr hNZ
      have hτ : 0 < K / m := div_pos hK hMass
      let t := max (max B T) ((K / m) * (M / ‖d 0‖ + 1))
      have htB : B ≤ t := (le_max_left _ _).trans (le_max_left _ _)
      have htT : T ≤ t := (le_max_right _ _).trans (le_max_left _ _)
      have htLarge : (K / m) * (M / ‖d 0‖ + 1) ≤ t := le_max_right _ _
      have htRatio : M / ‖d 0‖ + 1 ≤ t / (K / m) :=
        (le_div_iff₀ hτ).mpr (by simpa only [mul_comm] using htLarge)
      have hLarge : M / ‖d 0‖ < Real.exp (t / (K / m)) := by
        linarith only [htRatio, Real.add_one_le_exp (t / (K / m))]
      have hBoundD : ‖d t‖ ≤ M := by simpa [d, hAZero t htT] using hM t htB
      rw [hGrowing, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hBoundD
      exact ((div_lt_iff₀ hNorm).mp hLarge).not_ge hBoundD
    funext t
    have hEq := hGrowing t
    rw [hZero, smul_zero] at hEq
    exact sub_eq_zero.mp hEq

/-- For the continuous pulse in any fixed nonzero direction, the applied force
vanishes at every negative time but the terminal acceleration is already nonzero
and points along the pulse direction. -/
theorem abrahamLorentz_preacceleration_pulse
    {K m : ℝ} (hCoeff : 0 < K) (hMass : 0 < m)
    (e : EuclideanSpace ℝ (Fin 3)) (hDirection : e ≠ 0) {t : ℝ} (hBefore : t < 0) :
    abrahamLorentzPulse t • e = 0 ∧
      ∃ A : ℝ, 0 < A ∧
        abrahamLorentzTerminalAcceleration K m 1 (fun s => abrahamLorentzPulse s • e) t = A • e ∧
        abrahamLorentzTerminalAcceleration K m 1 (fun s => abrahamLorentzPulse s • e) t ≠ 0 := by
  let g (s : ℝ) := Real.exp (-((m / K) * s)) * abrahamLorentzPulse s
  have hPulseContinuous : Continuous abrahamLorentzPulse := by
    unfold abrahamLorentzPulse
    exact continuous_const.max (continuous_id.mul (continuous_const.sub continuous_id))
  have hg : Continuous g := by
    dsimp [g]
    fun_prop
  have hgNonneg (s : ℝ) : 0 ≤ g s :=
    mul_nonneg (Real.exp_pos _).le (le_max_left _ _)
  have hgHalf : 0 < g (1 / 2) := by
    dsimp [g, abrahamLorentzPulse]
    refine mul_pos (Real.exp_pos _) ?_
    norm_num
  have hPositive : 0 < ∫ s in t..1, g s := by
    have hCompare := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ => (0 : ℝ)) (g := g) (show t < 1 by linarith)
      continuous_const.continuousOn hg.continuousOn (fun s _ => hgNonneg s)
      ⟨1 / 2, ⟨by linarith, by norm_num⟩, hgHalf⟩
    simpa using hCompare
  let A := (Real.exp ((m / K) * t) / K) * ∫ s in t..1, g s
  have hA : 0 < A := mul_pos (div_pos (Real.exp_pos _) hCoeff) hPositive
  have hEq : abrahamLorentzTerminalAcceleration K m 1 (fun s => abrahamLorentzPulse s • e) t =
      A • e := by
    unfold abrahamLorentzTerminalAcceleration
    change (Real.exp ((m / K) * t) / K) •
      (∫ s in t..1, Real.exp (-((m / K) * s)) • abrahamLorentzPulse s • e) = A • e
    simp only [smul_smul]
    change (Real.exp ((m / K) * t) / K) • (∫ s in t..1, g s • e) = A • e
    simp only [intervalIntegral.integral_smul_const, smul_smul, A]
  have hPulseBefore : abrahamLorentzPulse t = 0 := by
    unfold abrahamLorentzPulse
    exact max_eq_left (mul_nonpos_of_nonpos_of_nonneg hBefore.le (by linarith))
  refine ⟨by rw [hPulseBefore, zero_smul], A, hA, hEq, ?_⟩
  rw [hEq]
  exact smul_ne_zero hA.ne' hDirection

end Coelestis.Electromagnetism
