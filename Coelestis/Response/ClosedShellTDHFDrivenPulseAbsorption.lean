import Coelestis.Response.ClosedShellTDHFDrivenObservableResponse
import Coelestis.Response.ClosedShellTDHFWorkBalance

/-!
# RS-09 · Quadratic energy absorption from a cyclic TDHF pulse

The actual finite closed-shell projector is driven by a varying one-body
matrix that returns to its stationary value at the end of the pulse.
With real symmetric ERIs and strict Casida stability, the electronic
energy change is quadratic in weak coupling, with a cubic remainder.
The coefficient is a nonnegative sum of squared resonant pulse
quadratures weighted by the closed-shell Casida strengths. This is a
finite-basis result for the electronic work along the actual solution.

Catalogue ID RS-09. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix MeasureTheory Set Coelestis.MeanField
open scoped Matrix MatrixOrder Matrix.Norms.Operator

namespace Coelestis.Response

variable {m o v : Type*}
variable [Fintype m]
variable [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- Quadratic electronic absorption coefficient of a finite Casida pulse. -/
noncomputable def rpaPulseAbsorption (ν d : m → ℝ) (a : ℝ → ℝ) (T : ℝ) : ℝ :=
  2 * ∑ i, (d i) ^ 2 *
    ((∫ t in (0 : ℝ)..T, Real.cos (ν i * t) * a t) ^ 2 +
      (∫ t in (0 : ℝ)..T, Real.sin (ν i * t) * a t) ^ 2)

open private modePosition modeMomentum mode_hasDerivAt from Coelestis.Response.ClosedShellTDHFRetardedResponse

private theorem modal_terminal_energy (ν : ℝ) (hν : ν ≠ 0) (a : ℝ → ℝ) (ha : Continuous a) (T : ℝ) :
    modeMomentum ν a T ^ 2 + ν ^ 2 * modePosition ν a T ^ 2 =
      (∫ t in (0 : ℝ)..T, Real.cos (ν * t) * a t) ^ 2 +
        (∫ t in (0 : ℝ)..T, Real.sin (ν * t) * a t) ^ 2 := by
  let c (t : ℝ) := Real.cos (ν * t) * a t
  let s (t : ℝ) := Real.sin (ν * t) * a t
  let C := ∫ t in (0 : ℝ)..T, c t
  let S := ∫ t in (0 : ℝ)..T, s t
  have hc : Continuous c := by unfold c; fun_prop
  have hs : Continuous s := by unfold s; fun_prop
  have hMomentum : modeMomentum ν a T = Real.cos (ν * T) * C + Real.sin (ν * T) * S := by
    calc
      modeMomentum ν a T = ∫ t in (0 : ℝ)..T,
          Real.cos (ν * T) * c t + Real.sin (ν * T) * s t := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp only [modeMomentum, c, s]
        rw [mul_sub, Real.cos_sub]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add ((hc.const_mul _).intervalIntegrable 0 T)
          ((hs.const_mul _).intervalIntegrable 0 T)]
        simp only [intervalIntegral.integral_const_mul, C, S]
  have hPosition : ν * modePosition ν a T = Real.sin (ν * T) * C - Real.cos (ν * T) * S := by
    calc
      ν * modePosition ν a T = ∫ t in (0 : ℝ)..T, Real.sin (ν * (T - t)) * a t := by
        rw [modePosition, ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t ht
        field_simp [hν] <;> ring
      _ = ∫ t in (0 : ℝ)..T, Real.sin (ν * T) * c t - Real.cos (ν * T) * s t := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp only [c, s]
        rw [mul_sub, Real.sin_sub]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub ((hc.const_mul _).intervalIntegrable 0 T)
          ((hs.const_mul _).intervalIntegrable 0 T)]
        simp only [intervalIntegral.integral_const_mul, C, S]
  change modeMomentum ν a T ^ 2 + ν ^ 2 * modePosition ν a T ^ 2 = C ^ 2 + S ^ 2
  rw [← mul_pow, hMomentum, hPosition]
  calc
    _ = (Real.sin (ν * T) ^ 2 + Real.cos (ν * T) ^ 2) * (C ^ 2 + S ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

private theorem modal_pulse_integral (ν : ℝ) (hν : ν ≠ 0) (a da : ℝ → ℝ)
    (ha : Continuous a) (hda : Continuous da) (hDeriv : ∀ t, HasDerivAt a (da t) t)
    (T : ℝ) (ha0 : a 0 = 0) (haT : a T = 0) :
    (∫ t in (0 : ℝ)..T, -(da t * modePosition ν a t)) =
      ((∫ t in (0 : ℝ)..T, Real.cos (ν * t) * a t) ^ 2 +
        (∫ t in (0 : ℝ)..T, Real.sin (ν * t) * a t) ^ 2) / 2 := by
  let q := modePosition ν a
  let p := modeMomentum ν a
  let F (t : ℝ) := (p t ^ 2 + ν ^ 2 * q t ^ 2) / 2 - a t * q t
  have hF (t : ℝ) : HasDerivAt F (-(da t * q t)) t := by
    have hq : HasDerivAt q (p t) t := (mode_hasDerivAt ν hν a ha t).1
    have hp : HasDerivAt p (a t - ν ^ 2 * q t) t := (mode_hasDerivAt ν hν a ha t).2
    have h := (((hp.pow 2).add ((hq.pow 2).const_mul (ν ^ 2))).div_const 2).sub
      ((hDeriv t).fun_mul hq)
    exact h.congr_deriv (by ring)
  have hqCont : Continuous q := continuous_iff_continuousAt.mpr fun t =>
    (mode_hasDerivAt ν hν a ha t).1.continuousAt
  have hIntegrand : Continuous (fun t => -(da t * q t)) := (hda.mul hqCont).neg
  change (∫ t in (0 : ℝ)..T, -(da t * q t)) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    (hIntegrand.intervalIntegrable 0 T)]
  have hZero : F 0 = 0 := by simp [F, p, q, modePosition, modeMomentum, ha0]
  have hEnd : F T = (p T ^ 2 + ν ^ 2 * q T ^ 2) / 2 := by simp [F, haT]
  rw [hZero, hEnd, sub_zero, modal_terminal_energy ν hν a ha T]

private theorem pulse_kernel_convolution (ν d : m → ℝ) (a : ℝ → ℝ) (ha : Continuous a)
    (t : ℝ) :
    (∫ s in (0 : ℝ)..t, rpaRetardedModalKernel ν d (t - s) * a s) =
      4 * ∑ i, (d i) ^ 2 * modePosition (ν i) a t := by
  let f (i : m) (s : ℝ) := (d i) ^ 2 * (Real.sin (ν i * (t - s)) / ν i * a s)
  have hf (i : m) : Continuous (f i) := by unfold f; fun_prop
  calc
    _ = ∫ s in (0 : ℝ)..t, 4 * ∑ i, f i s := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only [rpaRetardedModalKernel]
      rw [mul_assoc, Finset.sum_mul]
      apply congrArg (fun r : ℝ => 4 * r)
      apply Finset.sum_congr rfl
      intro i hi
      dsimp only [f]
      ring
    _ = 4 * ∑ i, ∫ s in (0 : ℝ)..t, f i s := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum (fun i _ => (hf i).intervalIntegrable 0 t)]
    _ = _ := by simp only [f, intervalIntegral.integral_const_mul, modePosition]

private theorem pulse_modal_work (ν d : m → ℝ) (hν : ∀ i, 0 < ν i) (a da : ℝ → ℝ)
    (hda : Continuous da) (hDeriv : ∀ t, HasDerivAt a (da t) t)
    (T : ℝ) (ha0 : a 0 = 0) (haT : a T = 0) :
    (∫ t in (0 : ℝ)..T, -da t * (4 * ∑ i, (d i) ^ 2 * modePosition (ν i) a t)) =
      rpaPulseAbsorption ν d a T := by
  have ha : Continuous a := continuous_iff_continuousAt.mpr fun t => (hDeriv t).continuousAt
  let f (i : m) (t : ℝ) := (d i) ^ 2 * (-(da t * modePosition (ν i) a t))
  have hf (i : m) : Continuous (f i) := by
    have hq : Continuous (modePosition (ν i) a) :=
      continuous_iff_continuousAt.mpr fun t =>
        (mode_hasDerivAt (ν i) (hν i).ne' a ha t).1.continuousAt
    exact ((hda.mul hq).neg).const_mul ((d i) ^ 2)
  have hMode (i : m) :
      (∫ t in (0 : ℝ)..T, -(da t * modePosition (ν i) a t)) =
        ((∫ t in (0 : ℝ)..T, Real.cos (ν i * t) * a t) ^ 2 +
          (∫ t in (0 : ℝ)..T, Real.sin (ν i * t) * a t) ^ 2) / 2 :=
    modal_pulse_integral (ν i) (hν i).ne' a da ha hda hDeriv T ha0 haT
  calc
    _ = ∫ t in (0 : ℝ)..T, 4 * ∑ i, f i t := by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [← mul_assoc, mul_comm (-da t) 4, mul_assoc, Finset.mul_sum]
      apply congrArg (fun r : ℝ => 4 * r)
      apply Finset.sum_congr rfl
      intro i hi
      dsimp only [f]
      ring
    _ = 4 * ∑ i, (d i) ^ 2 * (∫ t in (0 : ℝ)..T, -(da t * modePosition (ν i) a t)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum (fun i _ => (hf i).intervalIntegrable 0 T)]
      simp only [f, intervalIntegral.integral_const_mul]
    _ = _ := by
      unfold rpaPulseAbsorption
      simp only [hMode, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

set_option maxHeartbeats 450000 in
private theorem pulse_readout_error (M R da : ℝ → ℝ) (M0 η C L T : ℝ)
    (hM : Continuous M) (hR : Continuous R) (hda : Continuous da) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hZero : (∫ t in (0 : ℝ)..T, da t) = 0)
    (hCoeff : (∫ t in (0 : ℝ)..T, -da t * R t) = L)
    (hErr : ∀ t ∈ Icc (0 : ℝ) T, |M t - M0 - η * R t| ≤ C * η ^ 2) :
    |(∫ t in (0 : ℝ)..T, -η * da t * M t) - η ^ 2 * L| ≤
      (C * ∫ t in (0 : ℝ)..T, |da t|) * |η| ^ 3 := by
  let δ (t : ℝ) := M t - M0 - η * R t
  let f (t : ℝ) := (-η * M0) * da t
  let g (t : ℝ) := η ^ 2 * (-da t * R t)
  let q (t : ℝ) := -η * (da t * δ t)
  have hδ : Continuous δ := (hM.sub continuous_const).sub (hR.const_mul η)
  have hf : Continuous f := hda.const_mul _
  have hg : Continuous g := (hda.neg.mul hR).const_mul _
  have hq : Continuous q := (hda.mul hδ).const_mul _
  have hIntegral : (∫ t in (0 : ℝ)..T, -η * da t * M t) =
      (∫ t in (0 : ℝ)..T, f t) + (∫ t in (0 : ℝ)..T, g t) + (∫ t in (0 : ℝ)..T, q t) := by
    calc
      _ = ∫ t in (0 : ℝ)..T, f t + g t + q t := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp only [f, g, q, δ]
        ring
      _ = _ := by
        exact (intervalIntegral.integral_add ((hf.add hg).intervalIntegrable 0 T)
          (hq.intervalIntegrable 0 T)).trans
          (congrArg (fun r : ℝ => r + ∫ t in (0 : ℝ)..T, q t)
            (intervalIntegral.integral_add (hf.intervalIntegrable 0 T) (hg.intervalIntegrable 0 T)))
  have hF : (∫ t in (0 : ℝ)..T, f t) = 0 := by
    simp only [f, intervalIntegral.integral_const_mul, hZero, mul_zero]
  have hG : (∫ t in (0 : ℝ)..T, g t) = η ^ 2 * L := by
    simp only [g, intervalIntegral.integral_const_mul, hCoeff]
  rw [hIntegral, hF, hG, zero_add, add_sub_cancel_left]
  have hPoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : |q t| ≤ (C * |η| ^ 3) * |da t| := by
    have hE : |δ t| ≤ C * |η| ^ 2 := by simpa only [δ, sq_abs] using hErr t ht
    calc
      |q t| = |η| * (|da t| * |δ t|) := by
        dsimp only [q]
        rw [abs_mul, abs_neg, abs_mul]
      _ ≤ |η| * (|da t| * (C * |η| ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (abs_nonneg _)) (abs_nonneg _)
      _ = _ := by ring
  have hMono := intervalIntegral.integral_mono_on (μ := volume) hT
    (hq.abs.intervalIntegrable 0 T) ((hda.abs.const_mul (C * |η| ^ 3)).intervalIntegrable 0 T) hPoint
  calc
    _ ≤ ∫ t in (0 : ℝ)..T, |q t| := intervalIntegral.abs_integral_le_integral_abs hT
    _ ≤ ∫ t in (0 : ℝ)..T, (C * |η| ^ 3) * |da t| := hMono
    _ = _ := by rw [intervalIntegral.integral_const_mul]; ring

open private readoutLinear readoutLinear_apply from
  Coelestis.Response.ClosedShellTDHFDrivenObservableResponse

set_option maxHeartbeats 900000 in
/-- A cyclic pulse deposits the Casida quadratic energy in the actual
global nonlinear closed-shell projector, up to a two-sided cubic error
in the coupling. -/
theorem closedShellTDHF_driven_pulse_absorption
    (h0 : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (e : o ⊕ v → ℝ)
    (V : Matrix (o ⊕ v) (o ⊕ v) ℝ) (a da : ℝ → ℝ) (T : ℝ)
    (h0Herm : h0.IsHermitian) (hERI : IsRealERI g) (hV : V.IsSymm)
    (hDeriv : ∀ t, HasDerivAt a (da t) t) (hda : Continuous da)
    (hT : 0 ≤ T) (ha0 : a 0 = 0) (haT : a T = 0)
    (hCanon : closedShellFock h0 (fun p q r s => (g p q r s : ℂ))
      (fromBlocks (1 : Matrix o o ℂ) 0 0 0) = diagonal (fun i => (e i : ℂ)))
    (hS : (closedShellTDHFBlockA e g - closedShellTDHFBlockB g).PosDef)
    (hP : (closedShellTDHFBlockA e g + closedShellTDHFBlockB g).PosDef) :
    let P := (fromBlocks (1 : Matrix o o ℂ) 0 0 0 : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    let h (η t : ℝ) := h0 + η • closedShellTDHFEnvelopePerturbation V a t
    let G := fun p q r s => (g p q r s : ℂ)
    let J := CFC.sqrt (closedShellTDHFBlockA e g - closedShellTDHFBlockB g)
    let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
    let U : Matrix (v × o) (v × o) ℝ := hC.eigenvectorUnitary
    let ν i := Real.sqrt (hC.eigenvalues i)
    let d := Uᵀ *ᵥ (J *ᵥ voBlock V)
    let L := rpaPulseAbsorption ν d a T
    ∃ D : ℝ → ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ,
      (∀ η : ℝ, D η 0 = P ∧
        (∀ t, HasDerivAt (D η) (closedShellTDHFField (h η t) g (D η t)) t ∧
          (D η t).IsHermitian ∧ D η t * D η t = D η t) ∧
        (∀ D' : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ, D' 0 = P →
          (∀ t, HasDerivAt D' (closedShellTDHFField (h η t) g (D' t)) t) → D' = D η)) ∧
      0 ≤ L ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, |η| ≤ 1 →
        |closedShellEnergy h0 G (D η T) - closedShellEnergy h0 G P - η ^ 2 * L| ≤
          C * |η| ^ 3 := by
  dsimp only
  let P : Matrix (o ⊕ v) (o ⊕ v) ℂ := fromBlocks 1 0 0 0
  let G := fun p q r s => (g p q r s : ℂ)
  let Vc : Matrix (o ⊕ v) (o ⊕ v) ℂ := Matrix.of fun p q => (V p q : ℂ)
  let h (η t : ℝ) := h0 + η • closedShellTDHFEnvelopePerturbation V a t
  let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
  let U : Matrix (v × o) (v × o) ℝ := hC.eigenvectorUnitary
  let ν (i : v × o) := Real.sqrt (hC.eigenvalues i)
  let J := CFC.sqrt (closedShellTDHFBlockA e g - closedShellTDHFBlockB g)
  let d := Uᵀ *ᵥ (J *ᵥ voBlock V)
  let L := rpaPulseAbsorption ν d a T
  let R (t : ℝ) := 4 * ∑ i, (d i) ^ 2 * modePosition (ν i) a t
  have ha : Continuous a := continuous_iff_continuousAt.mpr fun t => (hDeriv t).continuousAt
  have hν (i : v × o) : 0 < ν i :=
    Real.sqrt_pos.2 ((QM.ManyBody.casidaMatrix_posDef hP hS).eigenvalues_pos i)
  have hObs := closedShellTDHF_driven_observable_response h0 g e V a h0Herm hERI hV ha hCanon hS hP
  dsimp only at hObs
  obtain ⟨D, x, y, _, _, hActual, hReadout, hWindow, hConvolution⟩ := hObs
  have hR (t : ℝ) (ht : 0 ≤ t) : 4 * (voBlock V ⬝ᵥ x t) = R t := by
    calc
      _ = ∫ s in (0 : ℝ)..t, rpaRetardedModalKernel ν d (t - s) * a s :=
        (hReadout V hV t ht).unique (hConvolution t ht)
      _ = _ := pulse_kernel_convolution ν d a ha t
  have hRcont : Continuous R := by
    have hTerm (i : v × o) : Continuous (fun t => (d i) ^ 2 * modePosition (ν i) a t) :=
      (continuous_iff_continuousAt.mpr fun t =>
        (mode_hasDerivAt (ν i) (hν i).ne' a ha t).1.continuousAt).const_mul ((d i) ^ 2)
    exact (continuous_finsetSum Finset.univ (fun i _ => hTerm i)).const_mul 4
  have hCoeff : (∫ t in (0 : ℝ)..T, -da t * R t) = L :=
    pulse_modal_work ν d hν a da hda hDeriv T ha0 haT
  have hZero : (∫ t in (0 : ℝ)..T, da t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDeriv t)
      (hda.intervalIntegrable 0 T), haT, ha0, sub_zero]
  have hPos : 0 ≤ L := by
    unfold L rpaPulseAbsorption
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hDriveEq (η t : ℝ) : h η t = h0 + (-η * a t) • Vc := by
    have hK : closedShellTDHFEnvelopePerturbation V a t = (-a t) • Vc := by
      ext p q
      simp [closedShellTDHFEnvelopePerturbation, Vc, Complex.real_smul]
    simp only [h, hK, smul_smul, neg_mul, mul_neg]
  obtain ⟨C, hCpos, hBound⟩ := hWindow V hV T hT
  have hNormIntegral : 0 ≤ ∫ t in (0 : ℝ)..T, |da t| :=
    intervalIntegral.integral_nonneg hT (fun _ _ => abs_nonneg _)
  refine ⟨D, hActual, hPos, C * (∫ t in (0 : ℝ)..T, |da t|),
    mul_nonneg hCpos hNormIntegral, ?_⟩
  intro η hη
  let M (t : ℝ) := closedShellTDHFOneBodyExpectation V (D η t)
  let M0 := closedShellTDHFOneBodyExpectation V P
  let dh (t : ℝ) := (-η * da t) • Vc
  have hDcont : Continuous (D η) :=
    continuous_iff_continuousAt.mpr fun t => ((hActual η).2.1 t).1.continuousAt
  have hMcont : Continuous M := by
    change Continuous (fun t => closedShellTDHFOneBodyExpectation V (D η t))
    simp_rw [← readoutLinear_apply]
    exact (readoutLinear V).continuous.comp hDcont
  have hdh : Continuous dh := (hda.const_mul (-η)).smul continuous_const
  have hh' (t : ℝ) : HasDerivAt (h η) (dh t) t := by
    rw [show h η = fun s => h0 + (-η * a s) • Vc from funext (hDriveEq η)]
    exact (((hDeriv t).const_mul (-η)).smul_const Vc).const_add h0
  have hWork := closedShellTDHF_energy_work_balance (h η) dh (D η) g
    (fun p q r s => (hERI p q r s).2) 0 T (fun t _ => hh' t) hdh.continuousOn
    (fun t _ => ((hActual η).2.1 t).1)
  have hEndpoints0 : h η 0 = h0 := by rw [hDriveEq, ha0, mul_zero, zero_smul, add_zero]
  have hEndpointsT : h η T = h0 := by rw [hDriveEq, haT, mul_zero, zero_smul, add_zero]
  rw [hEndpointsT, hEndpoints0, (hActual η).1] at hWork
  have hPower (t : ℝ) : 2 * (trace (dh t * D η t)).re = -η * da t * M t := by
    change 2 * (trace (((-η * da t) • Vc) * D η t)).re = _
    rw [smul_mul_assoc, trace_smul, Complex.smul_re]
    change 2 * ((-η * da t) * (trace (Vc * D η t)).re) = _
    change 2 * ((-η * da t) * (trace (Vc * D η t)).re) =
      -η * da t * (2 * (trace (Vc * D η t)).re)
    ring
  simp_rw [hPower] at hWork
  change closedShellEnergy h0 G (D η T) - closedShellEnergy h0 G P =
    ∫ t in (0 : ℝ)..T, -η * da t * M t at hWork
  rw [hWork]
  apply pulse_readout_error M R da M0 η C L T hMcont hRcont hda hT hCpos hZero hCoeff
  intro t ht
  have h := hBound t ht η hη
  rw [hR t ht.1] at h
  exact h

end Coelestis.Response
