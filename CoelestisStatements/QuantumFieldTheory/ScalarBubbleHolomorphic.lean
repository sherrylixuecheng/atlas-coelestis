import CoelestisStatements.QuantumFieldTheory.ScalarBubbleParameterReduction
import Mathlib

/-!
# QF-32 · Holomorphic continuation of the subtracted scalar bubble

The equal-mass Feynman-parameter bubble has a holomorphic extension to
the complex invariant-energy plane slit from the two-particle threshold.
On the spacelike real axis it agrees with the subtracted Euclidean radial
integral. A compact parameter interval gives a neighborhood-uniform bound
for differentiation under the integral. The original four-dimensional
loop reduction and invariant-edge boundary limit are separate steps.
-/

set_option autoImplicit false

open Set MeasureTheory Filter Complex
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- The invariant energy avoids the normal-threshold ray. -/
def scalarBubbleSlit (m : ℝ) : Set ℂ := {z | z.re < 4 * m ^ 2 ∨ z.im ≠ 0}

/-- The affine complex Feynman denominator. -/
def scalarBubbleComplexDenominator (m : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  ((m ^ 2 : ℝ) : ℂ) - z * ((x * (1 - x) : ℝ) : ℂ)

/-- Subtraction at zero fixes the additive constant of the analytic bubble. -/
noncomputable def scalarBubbleAnalytic (m : ℝ) (z : ℂ) : ℂ :=
  ∫ x in Icc (0 : ℝ) 1,
    Complex.log ((m ^ 2 : ℝ) : ℂ) - Complex.log (scalarBubbleComplexDenominator m z x)

private theorem scalar_bubble_denominator_slit {m : ℝ} (hm : 0 < m) {z : ℂ}
    (hz : z ∈ scalarBubbleSlit m) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    scalarBubbleComplexDenominator m z x ∈ Complex.slitPlane := by
  let q : ℝ := x * (1 - x)
  have hq : 0 ≤ q := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hq₁ : 4 * q ≤ 1 := by dsimp [q]; nlinarith [sq_nonneg (2 * x - 1)]
  have hRe : (scalarBubbleComplexDenominator m z x).re = m ^ 2 - z.re * q := by
    simp [scalarBubbleComplexDenominator, q, Complex.mul_re, ← Complex.ofReal_pow]
  have hIm : (scalarBubbleComplexDenominator m z x).im = -(z.im * q) := by
    simp [scalarBubbleComplexDenominator, q, Complex.mul_im, ← Complex.ofReal_pow]
  rw [Complex.mem_slitPlane_iff, hRe, hIm]
  rcases eq_or_lt_of_le hq with hzero | hpos
  · exact Or.inl (by rw [← hzero, mul_zero, sub_zero]; positivity)
  · rcases hz with hre | him
    · left
      have h₁ := mul_lt_mul_of_pos_right hre hpos
      have h₂ := mul_le_mul_of_nonneg_left hq₁ (sq_nonneg m)
      nlinarith
    · exact Or.inr (neg_ne_zero.mpr (mul_ne_zero him hpos.ne'))

set_option maxHeartbeats 400000 in
/-- The parameter log defines a complex differentiable amplitude off the cut. -/
theorem scalar_bubble_holomorphic (m : ℝ) (hm : 0 < m) :
    DifferentiableOn ℂ (scalarBubbleAnalytic m) (scalarBubbleSlit m) := by
  intro z hz
  let F (w : ℂ) (x : ℝ) :=
    Complex.log ((m ^ 2 : ℝ) : ℂ) - Complex.log (scalarBubbleComplexDenominator m w x)
  let G (w : ℂ) (x : ℝ) :=
    ((x * (1 - x) : ℝ) : ℂ) / scalarBubbleComplexDenominator m w x
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  have hOpen : IsOpen (scalarBubbleSlit m) := by
    change IsOpen ({z : ℂ | z.re < 4 * m ^ 2} ∪ {z : ℂ | z.im ≠ 0})
    exact (isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_ne_fun Complex.continuous_im continuous_const)
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hz)
  let B := Metric.closedBall z (ε / 2)
  have hB : B ⊆ scalarBubbleSlit m := fun w hw => hBall (show w ∈ Metric.ball z ε from
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt (by linarith)))
  have hBz : z ∈ B := Metric.mem_closedBall_self (by positivity)
  have hBN : B ∈ 𝓝 z := Metric.closedBall_mem_nhds _ (by positivity)
  have hNumerator : Continuous (fun p : ℂ × ℝ => ((p.2 * (1 - p.2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_snd.mul (continuous_const.sub continuous_snd))
  have hDen : Continuous (fun p : ℂ × ℝ => scalarBubbleComplexDenominator m p.1 p.2) :=
    continuous_const.sub (continuous_fst.mul hNumerator)
  have hC (w : ℂ) (hw : w ∈ B) : ContinuousOn (F w) (Icc 0 1) := by
    have hPair : Continuous (fun x : ℝ => (w, x)) := continuous_const.prodMk continuous_id
    have hX : Continuous (scalarBubbleComplexDenominator m w) := by
      have hComp := Continuous.comp (f := fun x : ℝ => (w, x))
        (g := fun p : ℂ × ℝ => scalarBubbleComplexDenominator m p.1 p.2) hDen hPair
      simpa only [Function.comp_def] using hComp
    have hLog : ContinuousOn (fun x => Complex.log (scalarBubbleComplexDenominator m w x))
        (Icc (0 : ℝ) 1) :=
      hX.continuousOn.clog (fun x hx => scalar_bubble_denominator_slit hm (hB hw) hx)
    exact (continuousOn_const (c := Complex.log ((m ^ 2 : ℝ) : ℂ))).sub hLog
  have hG : ContinuousOn (fun p : ℂ × ℝ => G p.1 p.2) (B ×ˢ Icc 0 1) := by
    apply ContinuousOn.div hNumerator.continuousOn hDen.continuousOn
    intro p hp
    exact (Complex.mem_slitPlane_iff_arg.mp
      (scalar_bubble_denominator_slit hm (hB hp.1) hp.2)).2
  obtain ⟨p, hp, hmax⟩ := ((isCompact_closedBall z (ε / 2)).prod isCompact_Icc).exists_isMaxOn
    ⟨(z, 0), hBz, by simp⟩ hG.norm
  have hDer (w : ℂ) (hw : w ∈ B) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun y => F y x) (G w x) w := by
    let q : ℂ := ((x * (1 - x) : ℝ) : ℂ)
    have hD : HasDerivAt (fun y => scalarBubbleComplexDenominator m y x) (-q) w := by
      exact ((hasDerivAt_const w ((m ^ 2 : ℝ) : ℂ)).fun_sub
        ((hasDerivAt_id' w).mul_const q)).congr_deriv (by simp)
    have hf := (hasDerivAt_const w (Complex.log ((m ^ 2 : ℝ) : ℂ))).fun_sub
      (hD.clog (scalar_bubble_denominator_slit hm (hB hw) hx))
    exact hf.congr_deriv (by simp only [G, q, zero_sub, neg_div, neg_neg])
  have hMeas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) μ :=
    Filter.Eventually.mono hBN fun w hw => (hC w hw).aestronglyMeasurable measurableSet_Icc
  have hInt : Integrable (F z) μ := (hC z hBz).integrableOn_Icc
  have hGz : ContinuousOn (G z) (Icc (0 : ℝ) 1) := by
    have hPair : Continuous (fun x : ℝ => (z, x)) := continuous_const.prodMk continuous_id
    have hMaps : MapsTo (fun x : ℝ => (z, x)) (Icc 0 1) (B ×ˢ Icc 0 1) :=
      fun x hx => ⟨hBz, hx⟩
    have hComp := hG.comp hPair.continuousOn hMaps
    simpa only [Function.comp_def] using hComp
  have hMaxBound (r : ℂ × ℝ) (hr : r ∈ B ×ˢ Icc (0 : ℝ) 1) :
      ‖G r.1 r.2‖ ≤ ‖G p.1 p.2‖ := by
    have h : ∀ r ∈ B ×ˢ Icc (0 : ℝ) 1, ‖G r.1 r.2‖ ≤ ‖G p.1 p.2‖ :=
      Filter.eventually_principal.mp hmax
    exact h r hr
  have hDom : ∀ᵐ x ∂μ, ∀ w ∈ B, ‖G w x‖ ≤ ‖G p.1 p.2‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
      with x hx
    intro w hw
    exact hMaxBound (w, x) ⟨hw, hx⟩
  have hAeD : ∀ᵐ x ∂μ, ∀ w ∈ B, HasDerivAt (fun y => F y x) (G w x) w := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
      with x hx
    exact fun w hw => hDer w hw x hx
  letI : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Icc 0 1
  have hBound : Integrable (fun _ : ℝ => ‖G p.1 p.2‖) μ := integrable_const _
  have hIntegral : HasDerivAt (fun w => ∫ x, F w x ∂μ) (∫ x, G z x ∂μ) z :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hBN hMeas hInt
      (hGz.aestronglyMeasurable measurableSet_Icc) hDom hBound hAeD).2
  exact hIntegral.differentiableAt.differentiableWithinAt

/-- The extension agrees with the actual subtracted radial integral
throughout the spacelike region. -/
theorem scalar_bubble_holomorphic_spacelike (m s : ℝ) (hm : 0 < m) (hs : s ≤ 0) :
    scalarBubbleAnalytic m (s : ℂ) =
      ((∫ x in Icc (0 : ℝ) 1, ∫ u in Ioi (0 : ℝ),
        (u / (u + scalarBubbleDenominator m s x) ^ 2 - u / (u + m ^ 2) ^ 2)) : ℂ) := by
  trans Complex.ofReal (∫ x in Icc (0 : ℝ) 1, ∫ u in Ioi (0 : ℝ),
    (u / (u + scalarBubbleDenominator m s x) ^ 2 - u / (u + m ^ 2) ^ 2 : ℝ))
  swap
  · rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x _
    dsimp only
    rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    dsimp only
    push_cast <;> ring
  rw [scalar_bubble_spacelike_log m s hm hs, ← integral_complex_ofReal]
  unfold scalarBubbleAnalytic
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
  have hq : s * x * (1 - x) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hs hx.1) (sub_nonneg.mpr hx.2)
  have hd : 0 < scalarBubbleDenominator m s x := by
    unfold scalarBubbleDenominator
    linarith
  have hD : scalarBubbleComplexDenominator m (s : ℂ) x = (scalarBubbleDenominator m s x : ℂ) := by
    simp [scalarBubbleComplexDenominator, scalarBubbleDenominator, Complex.ofReal_sub,
      Complex.ofReal_mul] <;> ring
  dsimp only
  rw [hD, ← Complex.ofReal_log hm2.le, ← Complex.ofReal_log hd.le,
    Real.log_div hm2.ne' hd.ne', Complex.ofReal_sub]

end Coelestis.QuantumFieldTheory
