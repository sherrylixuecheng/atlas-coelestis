import Physlib.Mathematics.SpecialFunctions.EllipticIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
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

Catalogue id: CM-17. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Set Filter Topology MeasureTheory

/-- Clock rate `dt/dφ` (in units of `1/ω`) of the pendulum phase. -/
noncomputable def pendulumClockRate (k φ : ℝ) : ℝ :=
  (1 - k ^ 2 * Real.sin φ ^ 2) ^ (-(1 / 2 : ℝ))

/-- Incomplete elliptic integral of the first kind. -/
noncomputable def pendulumClock (k φ : ℝ) : ℝ :=
  ∫ ψ in (0 : ℝ)..φ, pendulumClockRate k ψ

private lemma modulus_sq_lt_one {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) : k ^ 2 < 1 := by
  nlinarith

private lemma clockRadicand_pos {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (φ : ℝ) :
    0 < 1 - k ^ 2 * Real.sin φ ^ 2 :=
  Real.completeEllipticK_radicand_pos (modulus_sq_lt_one hk0 hk1) φ

private lemma clockRate_eq_inv_sqrt {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (φ : ℝ) :
    pendulumClockRate k φ = (Real.sqrt (1 - k ^ 2 * Real.sin φ ^ 2))⁻¹ := by
  unfold pendulumClockRate
  rw [Real.rpow_neg (clockRadicand_pos hk0 hk1 φ).le, Real.sqrt_eq_rpow]

private lemma clockRate_continuous {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Continuous (pendulumClockRate k) :=
  Real.continuous_completeEllipticK_integrand (modulus_sq_lt_one hk0 hk1)

private lemma one_le_clockRate {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (φ : ℝ) :
    1 ≤ pendulumClockRate k φ := by
  unfold pendulumClockRate
  refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos (clockRadicand_pos hk0 hk1 φ) ?_
    (by norm_num)
  have := mul_nonneg (sq_nonneg k) (sq_nonneg (Real.sin φ))
  linarith

private lemma clock_hasDerivAt {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (φ : ℝ) :
    HasDerivAt (pendulumClock k) (pendulumClockRate k φ) φ := by
  have hc := clockRate_continuous hk0 hk1
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private lemma clock_zero (k : ℝ) : pendulumClock k 0 = 0 := by
  simp [pendulumClock]

private lemma clock_strictMono {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    StrictMono (pendulumClock k) :=
  strictMono_of_deriv_pos fun φ => by
    rw [(clock_hasDerivAt hk0 hk1 φ).deriv]
    exact zero_lt_one.trans_le (one_le_clockRate hk0 hk1 φ)

private lemma clock_surjective {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Function.Surjective (pendulumClock k) := by
  have hSlope : Monotone (fun φ => pendulumClock k φ - φ) := by
    have hd (φ : ℝ) : HasDerivAt (fun s => pendulumClock k s - s) (pendulumClockRate k φ - 1) φ :=
      (clock_hasDerivAt hk0 hk1 φ).fun_sub (hasDerivAt_id' φ)
    exact monotone_of_deriv_nonneg (fun φ => (hd φ).differentiableAt) fun φ => by
      rw [(hd φ).deriv]
      linarith [one_le_clockRate hk0 hk1 φ]
  have hCont : Continuous (pendulumClock k) :=
    continuous_iff_continuousAt.2 fun φ => (clock_hasDerivAt hk0 hk1 φ).continuousAt
  intro y
  have hl := hSlope (show -|y| ≤ 0 from neg_nonpos.mpr (abs_nonneg y))
  have hr := hSlope (show (0 : ℝ) ≤ |y| from abs_nonneg y)
  dsimp only at hl hr
  rw [clock_zero] at hl hr
  exact intermediate_value_univ (-|y|) |y| hCont
    ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩

private lemma clockRate_periodic (k : ℝ) : Function.Periodic (pendulumClockRate k) Real.pi := by
  intro φ
  simp only [pendulumClockRate, Real.sin_add_pi, neg_sq]

private lemma clock_half_turn {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∫ ψ in (0 : ℝ)..Real.pi, pendulumClockRate k ψ = 2 * Real.completeEllipticK (k ^ 2) := by
  have hc := clockRate_continuous hk0 hk1
  have hSplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (hc.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
  have hReflect : ∫ ψ in (Real.pi / 2)..Real.pi, pendulumClockRate k ψ =
      ∫ ψ in (0 : ℝ)..(Real.pi / 2), pendulumClockRate k ψ := by
    have h := intervalIntegral.integral_comp_sub_left
      (a := 0) (b := Real.pi / 2) (pendulumClockRate k) Real.pi
    have hSym (ψ : ℝ) : pendulumClockRate k (Real.pi - ψ) = pendulumClockRate k ψ := by
      simp only [pendulumClockRate, Real.sin_pi_sub]
    simp only [hSym, sub_zero] at h
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h
    exact h.symm
  have hK : ∫ ψ in (0 : ℝ)..(Real.pi / 2), pendulumClockRate k ψ =
      Real.completeEllipticK (k ^ 2) := rfl
  rw [← hSplit, hReflect, hK]
  ring

private lemma clock_add_pi {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (φ : ℝ) :
    pendulumClock k (φ + Real.pi) = pendulumClock k φ + 2 * Real.completeEllipticK (k ^ 2) := by
  have hc := clockRate_continuous hk0 hk1
  have hSplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 φ)
    (hc.intervalIntegrable (μ := volume) φ (φ + Real.pi))
  have hShift := (clockRate_periodic k).intervalIntegral_add_eq φ 0
  rw [zero_add, clock_half_turn hk0 hk1] at hShift
  unfold pendulumClock
  rw [← hSplit, hShift]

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
  set K := Real.completeEllipticK (k ^ 2) with hKdef
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (pendulumClock k)
    (clock_strictMono hk0 hk1) (clock_surjective hk0 hk1)
  have hInverse (x : ℝ) : pendulumClock k (e.symm x) = x := e.apply_symm_apply x
  have hInverseLeft (φ : ℝ) : e.symm (pendulumClock k φ) = φ := e.symm_apply_apply φ
  let u : ℝ → ℝ := fun t => e.symm (ω * t)
  let s : ℝ → ℝ := fun t => Real.sqrt (1 - k ^ 2 * Real.sin (u t) ^ 2)
  have hs (t : ℝ) : 0 < s t := Real.sqrt_pos.mpr (clockRadicand_pos hk0 hk1 (u t))
  have hu (t : ℝ) : HasDerivAt u (ω * s t) t := by
    have hOuter : HasDerivAt (fun x => e.symm x) (pendulumClockRate k (e.symm (ω * t)))⁻¹
        (ω * t) :=
      (clock_hasDerivAt hk0 hk1 (e.symm (ω * t))).of_local_left_inverse
        e.symm.continuous.continuousAt
        (zero_lt_one.trans_le (one_le_clockRate hk0 hk1 _)).ne'
        (Eventually.of_forall hInverse)
    have hInner : HasDerivAt (fun r : ℝ => ω * r) (ω * 1) t := (hasDerivAt_id' t).const_mul ω
    have hComp := hOuter.comp t hInner
    refine hComp.congr_deriv ?_
    rw [clockRate_eq_inv_sqrt hk0 hk1, inv_inv]
    change s t * (ω * 1) = ω * s t
    ring
  have hu0 : u 0 = 0 := by
    change e.symm (ω * 0) = 0
    rw [mul_zero]
    have h := hInverseLeft 0
    rwa [clock_zero] at h
  have huMono : StrictMono u := by
    intro a b hab
    exact e.symm.strictMono (mul_lt_mul_of_pos_left hab hω)
  -- one full turn of the phase
  have huTurn (t : ℝ) : u (t + 4 * K / ω) = u t + 2 * Real.pi := by
    have hClock : pendulumClock k (u t + 2 * Real.pi) = ω * (t + 4 * K / ω) := by
      rw [show u t + 2 * Real.pi = u t + Real.pi + Real.pi by ring, clock_add_pi hk0 hk1,
        clock_add_pi hk0 hk1]
      change pendulumClock k (e.symm (ω * t)) + 2 * K + 2 * K = _
      have hCancel : ω * (4 * K / ω) = 4 * K := mul_div_cancel₀ _ hω.ne'
      rw [hInverse, mul_add, hCancel]
      ring
    change e.symm (ω * (t + 4 * K / ω)) = _
    rw [← hClock, hInverseLeft]
  have huQuarter : u (K / ω) = Real.pi / 2 := by
    have hClock : pendulumClock k (Real.pi / 2) = K := rfl
    change e.symm (ω * (K / ω)) = _
    rw [mul_div_cancel₀ K hω.ne', ← hClock, hInverseLeft]
  -- half-angle identities
  have hxLow (t : ℝ) : -1 < k * Real.sin (u t) := by
    have := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (u t)) hk0.le
    linarith
  have hxHigh (t : ℝ) : k * Real.sin (u t) < 1 := by
    have := mul_le_mul_of_nonneg_left (Real.sin_le_one (u t)) hk0.le
    linarith
  have hsForm (t : ℝ) : Real.sqrt (1 - (k * Real.sin (u t)) ^ 2) = s t := by
    rw [mul_pow]
  let θ : ℝ → ℝ := fun t => 2 * Real.arcsin (k * Real.sin (u t))
  let v : ℝ → ℝ := fun t => 2 * k * ω * Real.cos (u t)
  have hSinθ (t : ℝ) : Real.sin (θ t) = 2 * (k * Real.sin (u t)) * s t := by
    change Real.sin (2 * Real.arcsin (k * Real.sin (u t))) = _
    rw [Real.sin_two_mul, Real.sin_arcsin (hxLow t).le (hxHigh t).le, Real.cos_arcsin, hsForm]
  have hθ (t : ℝ) : HasDerivAt θ (v t) t := by
    have hSin : HasDerivAt (fun r => k * Real.sin (u r)) (k * (Real.cos (u t) * (ω * s t))) t :=
      ((hu t).sin).const_mul k
    have hArc := ((Real.hasDerivAt_arcsin (hxLow t).ne' (hxHigh t).ne).comp t hSin).const_mul 2
    refine hArc.congr_deriv ?_
    rw [hsForm]
    have hst := (hs t).ne'
    change 2 * (1 / s t * (k * (Real.cos (u t) * (ω * s t)))) = 2 * k * ω * Real.cos (u t)
    have hUnit : s t * (s t)⁻¹ = 1 := mul_inv_cancel₀ hst
    linear_combination (2 * k * ω * Real.cos (u t)) * hUnit
  have hv (t : ℝ) : HasDerivAt v (-(ω ^ 2 * Real.sin (θ t))) t := by
    refine (((hu t).cos).const_mul (2 * k * ω)).congr_deriv ?_
    rw [hSinθ]
    ring
  refine ⟨θ, v, hθ, hv, ?_, ?_, ?_, ?_, ?_⟩
  · change 2 * Real.arcsin (k * Real.sin (u 0)) = 0
    rw [hu0, Real.sin_zero, mul_zero, Real.arcsin_zero, mul_zero]
  · change 2 * k * ω * Real.cos (u 0) = _
    rw [hu0, Real.cos_zero, mul_one]
  · change 2 * Real.arcsin (k * Real.sin (u (K / ω))) = _
    rw [huQuarter, Real.sin_pi_div_two, mul_one]
  · change 2 * k * ω * Real.cos (u (K / ω)) = 0
    rw [huQuarter, Real.cos_pi_div_two, mul_zero]
  · constructor
    · have hKpos : 0 < 4 * K / ω := by
        have h := huMono.lt_iff_lt (a := 0) (b := 0 + 4 * K / ω)
        rw [huTurn 0] at h
        have := h.mp (by linarith [Real.pi_pos])
        linarith
      refine ⟨hKpos, fun t => ?_⟩
      change 2 * Real.arcsin (k * Real.sin (u (t + 4 * K / ω))) = _
      rw [huTurn, Real.sin_add_two_pi]
    · rintro T ⟨hT, hPeriod⟩
      have hvPeriod : v (0 + T) = v 0 := by
        have hShift : HasDerivAt (fun t => θ (t + T)) (v (0 + T) * 1) 0 :=
          (hθ (0 + T)).comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).add_const T)
        have hSame : (fun t => θ (t + T)) = θ := funext hPeriod
        rw [hSame, mul_one] at hShift
        exact hShift.unique (hθ 0)
      have hCos : Real.cos (u T) = 1 := by
        change 2 * k * ω * Real.cos (u (0 + T)) = 2 * k * ω * Real.cos (u 0) at hvPeriod
        rw [zero_add, hu0, Real.cos_zero] at hvPeriod
        have hne : 2 * k * ω ≠ 0 := by positivity
        exact mul_left_cancel₀ hne hvPeriod
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (u T)).mp hCos
      have huPos : 0 < u T := by
        have h := huMono hT
        rwa [hu0] at h
      have hnPos : 0 < n := by
        by_contra hNot
        have hnReal : (n : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hNot
        have := mul_nonpos_of_nonpos_of_nonneg hnReal Real.two_pi_pos.le
        linarith
      have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast hnPos
      have hTurnLe : u (0 + 4 * K / ω) ≤ u T := by
        rw [huTurn 0, hu0, ← hn]
        nlinarith [mul_nonneg (sub_nonneg.mpr hnOne) Real.two_pi_pos.le]
      have h := huMono.le_iff_le.mp hTurnLe
      linarith

end Coelestis.ClassicalMechanics
