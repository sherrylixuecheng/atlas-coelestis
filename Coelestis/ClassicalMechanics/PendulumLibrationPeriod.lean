import Physlib.Mathematics.SpecialFunctions.EllipticIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Exact period of the librating pendulum (CM-17)

Theory. Simple pendulum `θ'' = -ω² sin θ` with `ω² = g / ℓ`. Librations of amplitude
`θ₀ ∈ (0, π)` are labelled by the modulus `k = sin (θ₀ / 2) ∈ (0, 1)`.

Main result (`pendulum_libration_exact_period`). For `ω > 0` and `0 < k < 1` there is a globally
defined motion through the bottom with angular velocity `2 k ω`. It reaches the turning angle
`2 arcsin k` with zero velocity at time `K(k²) / ω`, and its least positive period is exactly
`4 K(k²) / ω`, where `K` is physlib's `Real.completeEllipticK` (parameter convention `m = k²`).
With `ω = √(g / ℓ)` this is `SimplePendulum.periodFormula θ₀`.

Proof sketch. The clock `F(φ) = ∫₀^φ (1 - k² sin²)^(-1/2)` is an increasing bijection of `ℝ` with
`F(φ + 2π) = F(φ) + 4K`. Put `u(t) = F⁻¹(ω t)` and `θ = 2 arcsin (k sin u)`. Then
`θ' = 2 k ω cos u`, `θ'' = -ω² sin θ`. A period `T` satisfies `θ'(T) = θ'(0)`, so `cos u(T) = 1`
and `u(T)` is a positive multiple of `2π`.

Not covered here: uniqueness of the motion (physlib `equationOfMotion_unique`), rotations
(`k > 1`), the separatrix (CM-42), the transfer to physlib's `EuclideanSpace` lift.

Catalogue id: CM-17. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace Coelestis.ClassicalMechanics

open Set Filter Topology MeasureTheory

/-- Clock rate `dt/dφ` (in units of `1/ω`) of the pendulum phase. -/
noncomputable def pendulumClockRate (k φ : ℝ) : ℝ :=
  (1 - k ^ 2 * Real.sin φ ^ 2) ^ (-(1 / 2 : ℝ))

/-- Incomplete elliptic integral of the first kind. -/
noncomputable def pendulumClock (k φ : ℝ) : ℝ :=
  ∫ ψ in (0 : ℝ)..φ, pendulumClockRate k ψ

/-- **Exact libration period.** The motion through the bottom with angular velocity `2 k ω`
exists for all time, turns at `2 arcsin k` after `K(k²)/ω`, and has least period `4 K(k²)/ω`. -/
theorem pendulum_libration_exact_period {ω k : ℝ} (hω : 0 < ω) (hk0 : 0 < k) (hk1 : k < 1) :
    ∃ θ v : ℝ → ℝ,
      (∀ t, HasDerivAt θ (v t) t) ∧
      (∀ t, HasDerivAt v (-(ω ^ 2 * Real.sin (θ t))) t) ∧
      θ 0 = 0 ∧ v 0 = 2 * k * ω ∧
      θ (Real.completeEllipticK (k ^ 2) / ω) = 2 * Real.arcsin k ∧
      v (Real.completeEllipticK (k ^ 2) / ω) = 0 ∧
      IsLeast {T : ℝ | 0 < T ∧ ∀ t, θ (t + T) = θ t}
        (4 * Real.completeEllipticK (k ^ 2) / ω) := by
  let rad (φ : ℝ) := 1 - k ^ 2 * Real.sin φ ^ 2
  let R (φ : ℝ) := pendulumClockRate k φ
  let F (φ : ℝ) := pendulumClock k φ
  let K := Real.completeEllipticK (k ^ 2)
  have hk2 : k ^ 2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hk1) (show 0 < 1 + k by linarith)]
  have hRad (φ : ℝ) : 0 < rad φ := Real.completeEllipticK_radicand_pos hk2 φ
  have hRadLe (φ : ℝ) : rad φ ≤ 1 := by
    dsimp [rad]
    nlinarith only [mul_nonneg (sq_nonneg k) (sq_nonneg (Real.sin φ))]
  have hR (φ : ℝ) : R φ = (Real.sqrt (rad φ))⁻¹ := by
    change rad φ ^ (-(1 / 2 : ℝ)) = _
    rw [Real.rpow_neg (hRad φ).le, Real.sqrt_eq_rpow]
  have hR1 (φ : ℝ) : 1 ≤ R φ := by
    rw [hR, ← one_div, le_div_iff₀ (Real.sqrt_pos.mpr (hRad φ)), one_mul]
    exact Real.sqrt_le_one.mpr (hRadLe φ)
  have hRC : Continuous R := Real.continuous_completeEllipticK_integrand hk2
  have hRI (a b : ℝ) : IntervalIntegrable R MeasureTheory.volume a b :=
    hRC.intervalIntegrable a b
  have hFD (φ : ℝ) : HasDerivAt F (R φ) φ :=
    intervalIntegral.integral_hasDerivAt_right (hRI _ _)
      hRC.aestronglyMeasurable.stronglyMeasurableAtFilter hRC.continuousAt
  have hFC : Continuous F := continuous_iff_continuousAt.mpr fun φ => (hFD φ).continuousAt
  have hF0 : F 0 = 0 := by simp [F, pendulumClock]
  have hFStep (a b : ℝ) (hab : a ≤ b) : b - a ≤ F b - F a := by
    have hJoin := intervalIntegral.integral_add_adjacent_intervals
      (hRI 0 a) (hRI a b)
    have hOne : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume a b :=
      continuous_const.intervalIntegrable a b
    have hInt := intervalIntegral.integral_mono_on hab hOne
      (hRI a b) (fun φ _ => hR1 φ)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hInt
    change F a + (∫ φ in a..b, R φ) = F b at hJoin
    linarith
  have hStrict : StrictMono F := fun a b hab => by linarith [hFStep a b hab.le]
  have hTop : Tendsto F atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_ge_atTop (max a 0)] with b hb
    have h := hFStep 0 b ((le_max_right a 0).trans hb)
    rw [hF0] at h
    linarith [le_max_left a 0]
  have hBot : Tendsto F atBot atBot := by
    refine tendsto_atBot.2 fun a => ?_
    filter_upwards [eventually_le_atBot (min a 0)] with b hb
    have h := hFStep b 0 (hb.trans (min_le_right a 0))
    rw [hF0] at h
    linarith [min_le_left a 0]
  let e : ℝ ≃o ℝ := OrderIso.ofSurjective (OrderEmbedding.ofStrictMono F hStrict) (hFC.surjective hTop hBot)
  have hE (p : ℝ) : F (e.symm p) = p := by
    change e (e.symm p) = p
    exact e.apply_symm_apply _
  let u (t : ℝ) := e.symm (ω * t)
  have hClock (t : ℝ) : F (u t) = ω * t := hE _
  have hu0 : u 0 = 0 := hStrict.injective (by rw [hClock, hF0, mul_zero])
  have hu (t : ℝ) : HasDerivAt u (ω * Real.sqrt (rad (u t))) t := by
    have hInv := HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
      (hFD (u t)) ((zero_lt_one.trans_le (hR1 (u t))).ne') (Eventually.of_forall hE)
    have hd := hInv.comp t ((hasDerivAt_id t).const_mul ω)
    change HasDerivAt (e.symm ∘ fun s => ω * s) (ω * Real.sqrt (rad (u t))) t
    simpa only [hR, inv_inv, mul_comm, mul_one] using hd
  let θ (t : ℝ) := 2 * Real.arcsin (k * Real.sin (u t))
  let v (t : ℝ) := 2 * k * ω * Real.cos (u t)
  have hArg (t : ℝ) : -1 < k * Real.sin (u t) ∧ k * Real.sin (u t) < 1 := by
    have hl := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (u t)) hk0.le
    have hr := mul_le_mul_of_nonneg_left (Real.sin_le_one (u t)) hk0.le
    constructor <;> linarith
  have hRadEq (φ : ℝ) : 1 - (k * Real.sin φ) ^ 2 = rad φ := by dsimp [rad]; ring
  have hθ (t : ℝ) : HasDerivAt θ (v t) t := by
    have hsin := ((Real.hasDerivAt_sin (u t)).comp t (hu t)).const_mul k
    have h := ((Real.hasDerivAt_arcsin (ne_of_gt (hArg t).1) (hArg t).2.ne).comp t hsin).const_mul 2
    convert h using 1
    · rfl
    · rw [hRadEq]
      unfold v
      field_simp [(Real.sqrt_pos.mpr (hRad (u t))).ne'] <;> ring
  have hv (t : ℝ) : HasDerivAt v (-(ω ^ 2 * Real.sin (θ t))) t := by
    convert ((Real.hasDerivAt_cos (u t)).comp t (hu t)).const_mul (2 * k * ω) using 1
    · rfl
    · unfold θ
      rw [Real.sin_two_mul, Real.sin_arcsin (hArg t).1.le (hArg t).2.le, Real.cos_arcsin, hRadEq]
      ring
  have hQuarter : F (Real.pi / 2) = K := rfl
  have hK : 0 < K := Real.completeEllipticK_pos hk2
  have huQuarter : u (K / ω) = Real.pi / 2 := by
    apply hStrict.injective
    rw [hClock, hQuarter]
    field_simp [hω.ne']
  have hPerPi : Function.Periodic R Real.pi := by
    intro φ
    dsimp [R, pendulumClockRate]
    rw [Real.sin_add_pi, neg_sq]
  have hPer : Function.Periodic R (2 * Real.pi) := by
    intro φ
    dsimp [R, pendulumClockRate]
    rw [Real.sin_add_two_pi]
  have hHalf : (∫ φ in Real.pi / 2..Real.pi, R φ) = K := by
    have hReflection (φ : ℝ) : R (Real.pi - φ) = R φ := by
      dsimp [R, pendulumClockRate]
      rw [Real.sin_pi_sub]
    have h := intervalIntegral.integral_comp_sub_left
      (a := Real.pi / 2) (b := Real.pi) R Real.pi
    simp_rw [hReflection, sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h
    exact h
  have hPi : F Real.pi = 2 * K := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hRI 0 (Real.pi / 2)) (hRI (Real.pi / 2) Real.pi)
    change F (Real.pi / 2) + (∫ φ in Real.pi / 2..Real.pi, R φ) = F Real.pi at h
    linarith
  have hPeriodClock : F (2 * Real.pi) = 4 * K := by
    have h := hPerPi.intervalIntegral_add_eq_add 0 Real.pi (fun a b => hRI a b)
    rw [zero_add, ← two_mul] at h
    change F (2 * Real.pi) = F Real.pi + F Real.pi at h
    linarith
  have hAdd (φ : ℝ) : F (φ + 2 * Real.pi) = F φ + 4 * K := by
    have h := hPer.intervalIntegral_add_eq_add 0 φ (fun a b => hRI a b)
    rw [zero_add] at h
    change F (φ + 2 * Real.pi) = F φ + F (2 * Real.pi) at h
    rw [hPeriodClock] at h
    exact h
  let T := 4 * K / ω
  have hT0 : 0 < T := by dsimp [T]; positivity
  have hAdvance (t : ℝ) : u (t + T) = u t + 2 * Real.pi := by
    apply hStrict.injective
    rw [hClock, hAdd, hClock]
    dsimp [T]
    field_simp [hω.ne'] <;> ring
  refine ⟨θ, v, hθ, hv, ?_, ?_, ?_, ?_, ⟨⟨hT0, ?_⟩, ?_⟩⟩
  · simp [θ, hu0]
  · simp [v, hu0]
  · change θ (K / ω) = _
    simp [θ, huQuarter]
  · change v (K / ω) = _
    simp [v, huQuarter]
  · intro t
    change θ (t + T) = θ t
    simp [θ, hAdvance t, Real.sin_add_two_pi]
  · intro t ht
    by_contra! hShort
    have hPhase0 : 0 < u t := by
      apply hStrict.lt_iff_lt.mp
      rw [hF0, hClock]
      exact mul_pos hω ht.1
    have hPhase1 : u t < 2 * Real.pi := by
      apply hStrict.lt_iff_lt.mp
      rw [hClock, hPeriodClock]
      change t < 4 * K / ω at hShort
      have hm := (lt_div_iff₀ hω).mp hShort
      nlinarith only [hm]
    have hSin : Real.sin (u t) = 0 := by
      have hAngle := ht.2 0
      simp only [zero_add, θ, hu0, Real.sin_zero, mul_zero, Real.arcsin_zero] at hAngle
      have hAsin : Real.arcsin (k * Real.sin (u t)) = Real.arcsin 0 := by
        rw [Real.arcsin_zero]; linarith
      have hZero := Real.strictMonoOn_arcsin.injOn
        (show k * Real.sin (u t) ∈ Icc (-1 : ℝ) 1 from ⟨(hArg t).1.le, (hArg t).2.le⟩)
        (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) hAsin
      exact (mul_eq_zero.mp hZero).resolve_left hk0.ne'
    have hPhase : u t = Real.pi := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (Real.sin_pos_of_pos_of_lt_pi hPhase0 hlt).ne' hSin
      · have hp := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt)
          (show u t - Real.pi < Real.pi by linarith)
        rw [Real.sin_sub_pi, hSin, neg_zero] at hp
        exact lt_irrefl _ hp
    have hV : v t = v 0 := by
      have hShift := (hθ (0 + t)).comp 0 ((hasDerivAt_id (0 : ℝ)).add_const t)
      have hEq : (fun s => θ (s + t)) = θ := funext ht.2
      change HasDerivAt (fun s => θ (s + t)) (v (0 + t) * 1) 0 at hShift
      rw [hEq, zero_add, mul_one] at hShift
      exact hShift.unique (hθ 0)
    simp only [v, hPhase, hu0, Real.cos_pi, Real.cos_zero, mul_neg, mul_one] at hV
    have hPositive : 0 < 2 * k * ω := by positivity
    linarith

end Coelestis.ClassicalMechanics
