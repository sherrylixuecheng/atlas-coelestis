import Mathlib

/-!
# FL-15 · Two-point momentum equation to a forced four-thirds balance

The real Hilbert inner product represents the ensemble average of dot
products. All vector fields below are increments at separation r. The
advective and Laplacian divergence identities are explicit homogeneity
inputs, as are stationarity and cancellation of pressure work. G denotes
the mean squared velocity gradient, so ε = νG. No radial four-fifths
law or smallness of a viscous correction is assumed here.
-/

set_option autoImplicit false
open Set
open scoped InnerProductSpace
namespace Coelestis.ContinuumMechanics

/-- A smooth radial reduction on [0,R]. T is the mixed third-order trace
and D is the radial derivative of the trace second moment. -/
structure KHMTrace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ν G R : ℝ) where
  u : ℝ → H
  dt : ℝ → H
  adv : ℝ → H
  pressure : ℝ → H
  lap : ℝ → H
  force : ℝ → H
  T : ℝ → ℝ
  D : ℝ → ℝ
  momentum : ∀ r ∈ Icc 0 R, dt r + adv r = -pressure r + ν • lap r + force r
  stationary : ∀ r ∈ Icc 0 R, ⟪u r, dt r⟫_ℝ = 0
  pressureWork : ∀ r ∈ Icc 0 R, ⟪u r, pressure r⟫_ℝ = 0
  transport : ∀ r ∈ Icc 0 R, HasDerivAt (fun s => s^2 * T s)
    (2 * r^2 * ⟪u r, adv r⟫_ℝ) r
  diffusion : ∀ r ∈ Icc 0 R, HasDerivAt (fun s => s^2 * D s)
    (r^2 * (⟪u r, lap r⟫_ℝ + 2 * G)) r

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ν G R : ℝ}

/-- Trace form of the stationary Kármán–Howarth–Monin equation. -/
theorem khm_trace_balance (A : KHMTrace H ν G R) {r : ℝ} (hr : r ∈ Icc 0 R) :
    HasDerivAt (fun s => s^2 * (A.T s - 2 * ν * A.D s))
      (r^2 * (-4 * (ν * G) + 2 * ⟪A.u r, A.force r⟫_ℝ)) r := by
  have h := congrArg (fun v => ⟪A.u r, v⟫_ℝ) (A.momentum r hr)
  simp only [inner_add_right, inner_neg_right, real_inner_smul_right,
    A.stationary r hr, A.pressureWork r hr, zero_add, neg_zero] at h
  convert (A.transport r hr).sub ((A.diffusion r hr).const_mul (2 * ν)) using 1
  · funext s
    simp only [Pi.sub_apply]
    ring
  · rw [h]
    ring

/-- RMS velocity bounded by U and an RMS Lipschitz force give a quadratic
error for the unnormalized viscous-corrected trace flux. -/
theorem khm_four_thirds (A : KHMTrace H ν G R) (U L : ℝ)
    (hu : ∀ s ∈ Icc 0 R, ‖A.u s‖ ≤ U)
    (hf : ∀ s ∈ Icc 0 R, ‖A.force s‖ ≤ L * s)
    {r : ℝ} (hr : r ∈ Ioc 0 R) :
    |A.T r - 2 * ν * A.D r + (4 / 3 : ℝ) * (ν * G) * r| ≤ U * L * r^2 / 2 := by
  let F := fun s => s^2 * (A.T s - 2 * ν * A.D s) + (4/3 : ℝ) * (ν * G) * s^3
  let B := fun s : ℝ => U * L * s^4 / 2
  have dF (s : ℝ) (hs : s ∈ Icc 0 R) :
      HasDerivAt F (2 * s^2 * ⟪A.u s, A.force s⟫_ℝ) s := by
    convert (khm_trace_balance A hs).add
      (((hasDerivAt_id' s).pow 3).const_mul ((4/3 : ℝ) * (ν * G))) using 1 <;>
      simp [F] <;> ring
  have dB (s : ℝ) : HasDerivAt B (2 * U * L * s^3) s := by
    convert ((((hasDerivAt_id' s).pow 4).const_mul (U * L)).div_const 2) using 1 <;>
      simp [B] <;> ring
  have hbound (s : ℝ) (hs : s ∈ Ico 0 R) :
      ‖2 * s^2 * ⟪A.u s, A.force s⟫_ℝ‖ ≤ 2 * U * L * s^3 := by
    have hm : s ∈ Icc 0 R := ⟨hs.1,hs.2.le⟩
    have hc := (abs_real_inner_le_norm (A.u s) (A.force s)).trans
      (mul_le_mul (hu s hm) (hf s hm) (norm_nonneg _) ((norm_nonneg _).trans (hu s hm)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ 2 * s^2 by positivity)]
    exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * s^2)).trans_eq (by ring)
  have hb := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (a := 0) (b := R) (B := B) (B' := fun s => 2 * U * L * s^3)
    (f := F) (f' := fun s => 2 * s^2 * ⟪A.u s, A.force s⟫_ℝ)
    (fun s hs => (dF s hs).continuousAt.continuousWithinAt)
    (fun s hs => (dF s ⟨hs.1,hs.2.le⟩).hasDerivWithinAt)
    (by simp [F,B] : ‖F 0‖ ≤ B 0) dB hbound (show r ∈ Icc 0 R from ⟨hr.1.le,hr.2⟩)
  have he : F r = r^2 * (A.T r - 2 * ν * A.D r + (4/3 : ℝ) * (ν * G) * r) := by
    unfold F
    ring
  rw [Real.norm_eq_abs, he, abs_mul, abs_of_nonneg (sq_nonneg r)] at hb
  apply le_of_mul_le_mul_left _ (pow_pos hr.1 2)
  exact hb.trans_eq (by unfold B; ring)

end Coelestis.ContinuumMechanics
