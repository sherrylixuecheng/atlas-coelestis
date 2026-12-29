import Lightlike.GR.Kerr
import Coelestis.GeneralRelativity.KerrSmarr

/-!
# GR-12 · Circular causal directions and frame dragging in the Kerr metric

In the actual Boyer–Lindquist metric, a circular direction at fixed radius and polar angle
can be normalized to have time component one. Its squared norm is a quadratic in its
angular velocity. The center of that quadratic is the unique zero-axial-momentum timelike
direction on the positive-Δ branch away from the axis. In the positive-spin ergoregion
every such causal direction rotates positively.

The circular interval's center and both endpoints tend to the existing Kerr horizon angular
velocity at the outer radial root. This is a limit of the regular tφ coefficients and of
the circular angular-velocity expressions.

Catalogue ids: GR-12 and GR-33 context. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Lightlike Matrix Real Set Filter Topology

namespace Coelestis.GeneralRelativity

/-- A circular coordinate direction with time component one. -/
def kerrCircularDirection (Ω : ℝ) : Fin 4 → ℝ := ![1, 0, 0, Ω]

/-- The actual Kerr squared norm of the normalized circular coordinate direction. -/
noncomputable def kerrCircularMetricNorm (M a : ℝ) (y : Fin 4 → ℝ) (Ω : ℝ) : ℝ :=
  ∑ i, ∑ j, kerrMetric M a y i j * kerrCircularDirection Ω i * kerrCircularDirection Ω j

/-- Angular momentum of the circular direction paired with the axial coordinate generator. -/
noncomputable def kerrCircularAxialMomentum (M a : ℝ) (y : Fin 4 → ℝ) (Ω : ℝ) : ℝ :=
  ∑ j, kerrMetric M a y 3 j * kerrCircularDirection Ω j

/-- The angular rate of the zero-axial-momentum normalized circular direction. -/
noncomputable def kerrFrameDraggingRate (M a : ℝ) (y : Fin 4 → ℝ) : ℝ :=
  -(kerrMetric M a y 0 3) / kerrMetric M a y 3 3

/-- The half-width of the circular causal angular interval in the exterior. -/
noncomputable def kerrCircularAngularHalfWidth (M a : ℝ) (y : Fin 4 → ℝ) : ℝ :=
  √(kerrD M a y) * sin (y 2) / kerrMetric M a y 3 3

private theorem kerr_axial_coefficient_pos {M a : ℝ} {y : Fin 4 → ℝ}
    (hM : 0 < M) (hr : 0 < y 1) (hθ : y 2 ∈ Ioo 0 π) :
    0 < kerrMetric M a y 3 3 := by
  have hSigma := kerrS_pos a hr
  have hSin := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  change 0 < (y 1 ^ 2 + a ^ 2 + 2 * M * a ^ 2 * y 1 * sin (y 2) ^ 2 / kerrS a y) *
    sin (y 2) ^ 2
  positivity

private theorem kerr_tphi_block_det (M a : ℝ) {y : Fin 4 → ℝ} (hr : 0 < y 1) :
    kerrMetric M a y 0 0 * kerrMetric M a y 3 3 - (kerrMetric M a y 0 3) ^ 2 =
      -(kerrD M a y * sin (y 2) ^ 2) := by
  let U := y 1 ^ 2 + a ^ 2
  let B := 2 * M * y 1
  let S := sin (y 2) ^ 2
  let radialSigma := kerrS a y
  have hSigma : 0 < radialSigma := kerrS_pos a hr
  have hIdentity : U - a ^ 2 * S = radialSigma := by
    dsimp [U, S, radialSigma, kerrS]
    have h := congrArg (fun x : ℝ => a ^ 2 * x) (sin_sq_add_cos_sq (y 2))
    linear_combination -h
  have hOffDiag : 2 * M * a * y 1 * S = B * a * S := by dsimp [B]; ring
  have hAxialTerm : 2 * M * a ^ 2 * y 1 * S = B * a ^ 2 * S := by dsimp [B]; ring
  have hDelta : kerrD M a y = U - B := by dsimp [kerrD, U, B]; ring
  rw [hDelta]
  change -(1 - B / radialSigma) * ((U + (2 * M * a ^ 2 * y 1 * S) / radialSigma) * S) -
    (-(2 * M * a * y 1 * S / radialSigma)) ^ 2 = -((U - B) * S)
  rw [hAxialTerm, hOffDiag]
  calc
    _ = (-U + B * (U - a ^ 2 * S) / radialSigma) * S := by
      field_simp [hSigma.ne'] <;> ring
    _ = _ := by
      rw [hIdentity, mul_div_cancel_right₀ B hSigma.ne']
      ring

private theorem kerr_circular_metric_norm_explicit (M a : ℝ) (y : Fin 4 → ℝ) (Ω : ℝ) :
    kerrCircularMetricNorm M a y Ω =
      kerrMetric M a y 0 0 + 2 * kerrMetric M a y 0 3 * Ω + kerrMetric M a y 3 3 * Ω ^ 2 := by
  simp [kerrCircularMetricNorm, kerrCircularDirection, Fin.sum_univ_four, kerrMetric] <;> ring

/-- The squared norm in the Kerr tφ block is a perfect square centered at the dragging rate,
minus the exact radial and angular offset. -/
theorem kerr_circular_metric_norm_complete_square {M a : ℝ} {y : Fin 4 → ℝ}
    (hM : 0 < M) (hr : 0 < y 1) (hθ : y 2 ∈ Ioo 0 π) (Ω : ℝ) :
    kerrCircularMetricNorm M a y Ω =
      kerrMetric M a y 3 3 * (Ω - kerrFrameDraggingRate M a y) ^ 2 -
        kerrD M a y * sin (y 2) ^ 2 / kerrMetric M a y 3 3 := by
  have hA := kerr_axial_coefficient_pos (a := a) hM hr hθ
  rw [kerr_circular_metric_norm_explicit]
  calc
    _ = kerrMetric M a y 3 3 * (Ω - kerrFrameDraggingRate M a y) ^ 2 +
        (kerrMetric M a y 0 0 * kerrMetric M a y 3 3 - (kerrMetric M a y 0 3) ^ 2) /
          kerrMetric M a y 3 3 := by
      unfold kerrFrameDraggingRate
      field_simp [hA.ne'] <;> ring
    _ = _ := by
      rw [kerr_tphi_block_det M a hr]
      ring

/-- Exact angular interval for circular causal directions, uniqueness and timelikeness of
the zero-axial-momentum direction, and forced positive rotation in the positive-spin
ergoregion. -/
theorem kerr_circular_exterior_causal_cone {M a : ℝ} {y : Fin 4 → ℝ}
    (hM : 0 < M) (hr : 0 < y 1) (hθ : y 2 ∈ Ioo 0 π) (hΔ : 0 < kerrD M a y) :
    let ω := kerrFrameDraggingRate M a y
    let width := kerrCircularAngularHalfWidth M a y
    (∀ Ω, kerrCircularMetricNorm M a y Ω ≤ 0 ↔ Ω ∈ Icc (ω - width) (ω + width)) ∧
    (∀ Ω, kerrCircularAxialMomentum M a y Ω = 0 ↔ Ω = ω) ∧
    kerrCircularMetricNorm M a y ω < 0 ∧
    (0 < a → 0 < kerrMetric M a y 0 0 →
      ∀ Ω, kerrCircularMetricNorm M a y Ω ≤ 0 → 0 < Ω) := by
  intro ω width
  let A := kerrMetric M a y 3 3
  let B := kerrMetric M a y 0 3
  let Δ := kerrD M a y
  let S := sin (y 2)
  have hA : 0 < A := kerr_axial_coefficient_pos (a := a) hM hr hθ
  have hSin : 0 < S := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hWidth : 0 < width := div_pos (mul_pos (Real.sqrt_pos.mpr hΔ) hSin) hA
  have hWidthSq : width ^ 2 = Δ * S ^ 2 / A ^ 2 := by
    change (√Δ * S / A) ^ 2 = _
    rw [div_pow, mul_pow, Real.sq_sqrt hΔ.le]
  have hNorm (Ω : ℝ) :
      kerrCircularMetricNorm M a y Ω = A * ((Ω - ω) ^ 2 - width ^ 2) := by
    rw [kerr_circular_metric_norm_complete_square hM hr hθ Ω, hWidthSq]
    change A * (Ω - ω) ^ 2 - Δ * S ^ 2 / A = _
    field_simp [hA.ne'] <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Ω
    have hAbs : (Ω - ω) ^ 2 ≤ width ^ 2 ↔ |Ω - ω| ≤ width := by
      rw [← sq_abs (Ω - ω), sq_le_sq₀ (abs_nonneg _) hWidth.le]
    have hOrder : A * ((Ω - ω) ^ 2 - width ^ 2) ≤ 0 ↔ (Ω - ω) ^ 2 ≤ width ^ 2 := by
      constructor
      · intro h
        apply sub_nonpos.mp
        by_contra! hPositive
        exact (not_le_of_gt (mul_pos hA hPositive)) h
      · intro h
        have hMul := mul_le_mul_of_nonneg_left (sub_nonpos.mpr h) hA.le
        simpa only [mul_zero] using hMul
    rw [hNorm Ω, hOrder, hAbs, abs_le, mem_Icc]
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro Ω
    have hMomentum : kerrCircularAxialMomentum M a y Ω = A * (Ω - ω) := by
      change (∑ j, kerrMetric M a y 3 j * kerrCircularDirection Ω j) = _
      have hAx : (∑ j, kerrMetric M a y 3 j * kerrCircularDirection Ω j) = B + A * Ω := by
        simp [A, B, kerrCircularDirection, Fin.sum_univ_four, kerrMetric]
      rw [hAx]
      change B + A * Ω = A * (Ω - (-B / A))
      field_simp [hA.ne'] <;> ring
    rw [hMomentum, mul_eq_zero, or_iff_right hA.ne', sub_eq_zero]
  · rw [hNorm ω, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_sub]
    exact mul_neg_of_pos_of_neg hA (neg_lt_zero.mpr (pow_pos hWidth 2))
  · intro ha hErgo Ω hCausal
    have hB : B < 0 := by
      have hSigma := kerrS_pos a hr
      change -(2 * M * a * y 1 * sin (y 2) ^ 2 / kerrS a y) < 0
      exact neg_lt_zero.mpr (by positivity)
    by_contra! hΩ
    have hMixed : 0 ≤ 2 * B * Ω :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) hΩ
    have hAxial : 0 ≤ A * Ω ^ 2 := mul_nonneg hA.le (sq_nonneg _)
    have hExpanded := kerr_circular_metric_norm_explicit M a y Ω
    change kerrCircularMetricNorm M a y Ω = kerrMetric M a y 0 0 + 2 * B * Ω + A * Ω ^ 2 at hExpanded
    linarith

private def kerrRadialPoint (θ r : ℝ) : Fin 4 → ℝ := ![0, r, θ, 0]

private noncomputable def kerrRadialSigma (a θ r : ℝ) : ℝ := r ^ 2 + a ^ 2 * cos θ ^ 2

private theorem kerr_radial_tphi_coefficients (M a θ r : ℝ) :
    kerrMetric M a (kerrRadialPoint θ r) 0 3 =
        -(2 * M * a * r * sin θ ^ 2 / kerrRadialSigma a θ r) ∧
    kerrMetric M a (kerrRadialPoint θ r) 3 3 =
        (r ^ 2 + a ^ 2 + 2 * M * a ^ 2 * r * sin θ ^ 2 / kerrRadialSigma a θ r) * sin θ ^ 2 :=
  ⟨rfl, rfl⟩

private theorem kerr_radial_tphi_continuous {M a θ r : ℝ} (hr : 0 < r) :
    ContinuousAt (fun x => kerrMetric M a (kerrRadialPoint θ x) 0 3) r ∧
    ContinuousAt (fun x => kerrMetric M a (kerrRadialPoint θ x) 3 3) r := by
  have hSigma : 0 < kerrRadialSigma a θ r := by
    unfold kerrRadialSigma
    positivity
  have hSigmaCont : Continuous (kerrRadialSigma a θ) := by
    unfold kerrRadialSigma
    fun_prop
  have hMixed : (fun x => kerrMetric M a (kerrRadialPoint θ x) 0 3) =
      fun x => -(2 * M * a * x * sin θ ^ 2 / kerrRadialSigma a θ x) :=
    funext fun x => (kerr_radial_tphi_coefficients M a θ x).1
  have hAxial : (fun x => kerrMetric M a (kerrRadialPoint θ x) 3 3) =
      fun x => (x ^ 2 + a ^ 2 + 2 * M * a ^ 2 * x * sin θ ^ 2 /
        kerrRadialSigma a θ x) * sin θ ^ 2 :=
    funext fun x => (kerr_radial_tphi_coefficients M a θ x).2
  rw [hMixed, hAxial]
  have hLinear : ContinuousAt (fun x : ℝ => 2 * M * a * x * sin θ ^ 2) r := by fun_prop
  have hQuadratic : ContinuousAt (fun x : ℝ => x ^ 2 + a ^ 2) r := by fun_prop
  have hSecond : ContinuousAt (fun x : ℝ => 2 * M * a ^ 2 * x * sin θ ^ 2) r := by fun_prop
  exact ⟨(hLinear.div hSigmaCont.continuousAt hSigma.ne').neg,
    (hQuadratic.add (hSecond.div hSigmaCont.continuousAt hSigma.ne')).mul continuousAt_const⟩

set_option maxHeartbeats 400000 in
private theorem kerr_radial_angular_rates_continuous {M a θ r : ℝ}
    (hM : 0 < M) (hr : 0 < r) (hθ : θ ∈ Ioo 0 π) :
    ContinuousAt (fun x => kerrFrameDraggingRate M a (kerrRadialPoint θ x)) r ∧
    ContinuousAt (fun x => kerrCircularAngularHalfWidth M a (kerrRadialPoint θ x)) r := by
  have hAxial : 0 < kerrMetric M a (kerrRadialPoint θ r) 3 3 :=
    kerr_axial_coefficient_pos (a := a) (y := kerrRadialPoint θ r) hM hr hθ
  obtain ⟨hMixedCont, hAxialCont⟩ := kerr_radial_tphi_continuous (M := M) (a := a) (θ := θ) hr
  have hDelta : Continuous (fun x : ℝ => kerrD M a (kerrRadialPoint θ x)) := by
    change Continuous (fun x : ℝ => x ^ 2 - 2 * M * x + a ^ 2)
    fun_prop
  constructor
  · unfold kerrFrameDraggingRate
    exact hMixedCont.neg.div hAxialCont hAxial.ne'
  · change ContinuousAt (fun x : ℝ => √(kerrD M a (kerrRadialPoint θ x)) * sin θ /
        kerrMetric M a (kerrRadialPoint θ x) 3 3) r
    have hSqrt : ContinuousAt (fun x : ℝ => √(kerrD M a (kerrRadialPoint θ x))) r :=
      (Real.continuous_sqrt.comp hDelta).continuousAt
    have hSin : ContinuousAt (fun _ : ℝ => sin θ) r := continuousAt_const
    have hNumerator : ContinuousAt (fun x : ℝ => √(kerrD M a (kerrRadialPoint θ x)) * sin θ) r :=
      hSqrt.mul hSin
    exact hNumerator.div hAxialCont hAxial.ne'

private theorem kerr_outer_horizon_dragging_value {M a θ : ℝ}
    (hM : 0 < M) (hSpin : a ^ 2 ≤ M ^ 2) (hθ : θ ∈ Ioo 0 π) :
    kerrFrameDraggingRate M a (kerrRadialPoint θ (kerrRPlus M a)) =
      kerrAngularVelocity M a := by
  let r := kerrRPlus M a
  let S := sin θ
  let U := r ^ 2 + a ^ 2
  let G := kerrRadialSigma a θ r
  have hr : 0 < r := by dsimp [r, kerrRPlus]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have hG : 0 < G := by dsimp [G, kerrRadialSigma]; positivity
  have hSin : 0 < S := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hRoot : U = 2 * M * r := kerr_rPlus_sq_add M a hSpin
  have hGAdd : G + a ^ 2 * S ^ 2 = U := by
    dsimp [G, kerrRadialSigma, S, U]
    have h := congrArg (fun b : ℝ => a ^ 2 * b) (sin_sq_add_cos_sq θ)
    linear_combination h
  obtain ⟨hMixed, hAxial⟩ := kerr_radial_tphi_coefficients M a θ r
  have hMixedVal : kerrMetric M a (kerrRadialPoint θ r) 0 3 = -(U * a * S ^ 2 / G) := by
    rw [hMixed, hRoot]
    change -(2 * M * a * r * S ^ 2 / G) = -(2 * M * r * a * S ^ 2 / G)
    ring
  have hAxialVal : kerrMetric M a (kerrRadialPoint θ r) 3 3 = U ^ 2 * S ^ 2 / G := by
    rw [hAxial]
    change (U + 2 * M * a ^ 2 * r * S ^ 2 / G) * S ^ 2 = _
    have hCoeff : 2 * M * a ^ 2 * r = U * a ^ 2 := by rw [hRoot]; ring
    rw [hCoeff]
    calc
      _ = U * (G + a ^ 2 * S ^ 2) * S ^ 2 / G := by
        field_simp [hG.ne'] <;> ring
      _ = _ := by rw [hGAdd]; ring
  change -(kerrMetric M a (kerrRadialPoint θ r) 0 3) /
    kerrMetric M a (kerrRadialPoint θ r) 3 3 = a / U
  rw [hMixedVal, hAxialVal]
  field_simp [hG.ne', hU.ne', hSin.ne'] <;> ring

/-- The circular cone's center and both endpoints tend to the Kerr horizon angular velocity
from larger radii. The endpoint value of the center is formed only from tφ coefficients. -/
theorem kerr_circular_dragging_outer_horizon_limit {M a θ : ℝ}
    (hM : 0 < M) (hSpin : a ^ 2 ≤ M ^ 2) (hθ : θ ∈ Ioo 0 π) :
    let point (r : ℝ) : Fin 4 → ℝ := ![0, r, θ, 0]
    let rPlus := kerrRPlus M a
    let ω (r : ℝ) := kerrFrameDraggingRate M a (point r)
    let width (r : ℝ) := kerrCircularAngularHalfWidth M a (point r)
    ω rPlus = kerrAngularVelocity M a ∧
    Tendsto ω (𝓝[>] rPlus) (𝓝 (kerrAngularVelocity M a)) ∧
    Tendsto (fun r => ω r - width r) (𝓝[>] rPlus) (𝓝 (kerrAngularVelocity M a)) ∧
    Tendsto (fun r => ω r + width r) (𝓝[>] rPlus) (𝓝 (kerrAngularVelocity M a)) := by
  intro point rPlus ω width
  have hrPlus : 0 < rPlus := by dsimp [rPlus, kerrRPlus]; positivity
  have hωValue : ω rPlus = kerrAngularVelocity M a :=
    kerr_outer_horizon_dragging_value hM hSpin hθ
  have hΔ₀ : kerrD M a (point rPlus) = 0 := by
    have hRoot : rPlus ^ 2 + a ^ 2 = 2 * M * rPlus := kerr_rPlus_sq_add M a hSpin
    change rPlus ^ 2 - 2 * M * rPlus + a ^ 2 = 0
    linarith
  have hWidthValue : width rPlus = 0 := by
    change √(kerrD M a (point rPlus)) * sin θ / kerrMetric M a (point rPlus) 3 3 = 0
    rw [hΔ₀, Real.sqrt_zero, zero_mul, zero_div]
  have hCont := kerr_radial_angular_rates_continuous (M := M) (a := a) hM hrPlus hθ
  have hωCont : ContinuousAt ω rPlus := hCont.1
  have hWidthCont : ContinuousAt width rPlus := hCont.2
  have hωLimit : Tendsto ω (𝓝[>] rPlus) (𝓝 (kerrAngularVelocity M a)) := by
    rw [← hωValue]
    exact hωCont.continuousWithinAt
  have hWidthLimit : Tendsto width (𝓝[>] rPlus) (𝓝 0) := by
    rw [← hWidthValue]
    exact hWidthCont.continuousWithinAt
  exact ⟨hωValue, hωLimit, by simpa only [sub_zero] using hωLimit.sub hWidthLimit,
    by simpa only [add_zero] using hωLimit.add hWidthLimit⟩

end Coelestis.GeneralRelativity
