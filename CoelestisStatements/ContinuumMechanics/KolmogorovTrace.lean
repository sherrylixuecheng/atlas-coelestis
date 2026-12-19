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
  sorry

/-- RMS velocity bounded by U and an RMS Lipschitz force give a quadratic
error for the unnormalized viscous-corrected trace flux. -/
theorem khm_four_thirds (A : KHMTrace H ν G R) (U L : ℝ)
    (hu : ∀ s ∈ Icc 0 R, ‖A.u s‖ ≤ U)
    (hf : ∀ s ∈ Icc 0 R, ‖A.force s‖ ≤ L * s)
    {r : ℝ} (hr : r ∈ Ioc 0 R) :
    |A.T r - 2 * ν * A.D r + (4 / 3 : ℝ) * (ν * G) * r| ≤ U * L * r^2 / 2 := by
  sorry

end Coelestis.ContinuumMechanics
