import Mathlib

/-!
# QF-31 · Noncommuting adiabatic comparison by integration by parts

The physical propagator solves the fast equation, and the inverse comparison
propagator includes the transport correction. If that correction is a
commutator with the instantaneous generator, differentiating its commutator
primitive gives a first-order error bound on a finite switching interval.
The proof does not require the fast generators at different times to commute.
A separate calculation identifies the projection transport correction from
the differentiated projection equation. A split two-band model has an
explicit primitive given by the inverse gap. The comparison evolution
transports the moving projection exactly. General gapped paths and the
infinite incoming limit are separate steps.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.QuantumFieldTheory

/-- The Kato correction intertwines the derivative of an idempotent. -/
theorem gellMannLow_projection_transport {B : Type*} [Ring B]
    (P dP : B) (hP : P * P = P) (hdP : dP * P + P * dP = dP) :
    (dP * P - P * dP) * P - P * (dP * P - P * dP) = dP := by
  have hpdp : P * dP * P = 0 := by
    have h := congrArg (fun x => P * x) hdP
    simp only [mul_add, ← mul_assoc, hP] at h
    exact add_right_cancel (h.trans (zero_add _).symm)
  calc
    _ = dP * (P * P) + (P * P) * dP - (P * dP * P + P * dP * P) := by
      noncomm_ring
    _ = dP := by rw [hP, hpdp, add_zero, sub_zero, hdP]

/-- In a split two-band generator the inverse gap gives an explicit commutator primitive. -/
theorem gellMannLow_twoBand_primitive {B : Type*} [Ring B] [Algebra ℝ B]
    (P dP : B) (a b : ℝ) (hGap : b - a ≠ 0) :
    let H := a • P + b • (1 - P)
    let X := (b - a)⁻¹ • dP
    H * X - X * H = dP * P - P * dP := by
  dsimp only
  have hH : (a • P + b • (1 - P)) * dP - dP * (a • P + b • (1 - P)) =
      (b - a) • (dP * P - P * dP) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, smul_sub, sub_smul]
    abel
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hH, smul_smul,
    inv_mul_cancel₀ hGap, one_smul]

/-- The comparison evolution differs from the physical one by a bounded term of order ε. -/
theorem gellMannLow_adiabatic_comparison {B : Type*}
    [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (U Y H K X dX : ℝ → B) (ε T C D : ℝ) (hε : 0 < ε) (hT : 0 ≤ T)
    (hU : ∀ t ∈ Icc 0 T, HasDerivAt U ((ε⁻¹ • H t) * U t) t)
    (hY : ∀ t ∈ Icc 0 T, HasDerivAt Y (-(Y t * (ε⁻¹ • H t + K t))) t)
    (hX : ∀ t ∈ Icc 0 T, HasDerivAt X (dX t) t)
    (hComm : ∀ t ∈ Icc 0 T, H t * X t - X t * H t = K t)
    (hStart : Y 0 * U 0 = 1)
    (hInt : IntervalIntegrable (fun t => Y t * (dX t - K t * X t) * U t) volume 0 T)
    (hKernel : ∀ t ∈ Icc 0 T, ‖Y t * (dX t - K t * X t) * U t‖ ≤ C)
    (hBoundary : ‖Y T * X T * U T - Y 0 * X 0 * U 0‖ ≤ D) :
    ‖Y T * U T - 1‖ ≤ ε * (D + C * T) := by
  let F : ℝ → B := fun t => Y t * (dX t - K t * X t) * U t
  let Z : ℝ → B := fun t => Y t * X t * U t - ε⁻¹ • (Y t * U t)
  have hZ (t : ℝ) (ht : t ∈ uIcc 0 T) : HasDerivAt Z (F t) t := by
    rw [uIcc_of_le hT] at ht
    have h := (((hY t ht).mul (hX t ht)).mul (hU t ht)).sub
      (((hY t ht).mul (hU t ht)).const_smul ε⁻¹)
    convert h using 1
    have hscaled : (ε⁻¹ • H t) * X t - X t * (ε⁻¹ • H t) = ε⁻¹ • K t := by
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hComm t ht]
    dsimp [F]
    have hphysical :
        -(Y t * (ε⁻¹ • H t + K t)) * U t + Y t * ((ε⁻¹ • H t) * U t) =
          -(Y t * K t * U t) := by noncomm_ring
    rw [hphysical, smul_neg, ← smul_mul_assoc, ← mul_smul_comm, ← hscaled]
    noncomm_ring
  have hFTC : (∫ t in 0..T, F t) = Z T - Z 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hZ hInt
  have hCancel (x : B) : ε • (ε⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  have hError : Y T * U T - 1 =
      ε • ((Y T * X T * U T - Y 0 * X 0 * U 0) - ∫ t in 0..T, F t) := by
    rw [hFTC]
    dsimp [Z]
    simp only [smul_sub, hCancel, hStart]
    abel
  have hIntegral : ‖∫ t in 0..T, F t‖ ≤ C * T := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (f := F) (C := C) (fun x hx => hKernel x ⟨(uIoc_of_le hT ▸ hx).1.le,
        (uIoc_of_le hT ▸ hx).2⟩)
    simpa [sub_zero, abs_of_nonneg hT] using hb
  rw [hError, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add hBoundary hIntegral)) hε.le

/-- The comparison evolution exactly transports the supplied instantaneous projection. -/
theorem gellMannLow_comparison_transports {B : Type*}
    [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (V Y H K P dP : ℝ → B) (T : ℝ) (hT : 0 ≤ T)
    (hV : ∀ t ∈ Icc 0 T, HasDerivAt V ((H t + K t) * V t) t)
    (hY : ∀ t ∈ Icc 0 T, HasDerivAt Y (-(Y t * (H t + K t))) t)
    (hP : ∀ t ∈ Icc 0 T, HasDerivAt P (dP t) t)
    (hComm : ∀ t ∈ Icc 0 T, Commute (H t) (P t))
    (hK : ∀ t ∈ Icc 0 T, K t * P t - P t * K t = dP t)
    (hV₀ : V 0 = 1) (hY₀ : Y 0 = 1) :
    Y T * P T * V T = P 0 := by
  have h (t : ℝ) (ht : t ∈ uIcc 0 T) :
      HasDerivAt (fun s => Y s * P s * V s) 0 t := by
    rw [uIcc_of_le hT] at ht
    convert ((hY t ht).mul (hP t ht)).mul (hV t ht) using 1
    have hc : H t * P t = P t * H t := hComm t ht
    rw [← hK t ht]
    simp only [Pi.mul_apply]
    calc
      0 = -(Y t * (H t * P t - P t * H t) * V t) := by rw [hc, sub_self, mul_zero, zero_mul, neg_zero]
      _ = _ := by noncomm_ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (continuous_const.intervalIntegrable 0 T : IntervalIntegrable (fun _ => (0 : B)) volume 0 T)
  simp only [intervalIntegral.integral_zero, hY₀, hV₀, one_mul, mul_one] at hFTC
  exact sub_eq_zero.mp hFTC.symm

end Coelestis.QuantumFieldTheory
