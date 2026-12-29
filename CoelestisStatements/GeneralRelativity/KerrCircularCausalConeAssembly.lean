import Lightlike.GR.Kerr
import CoelestisStatements.GeneralRelativity.KerrSmarr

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

/-- The squared norm in the Kerr tφ block is a perfect square centered at the dragging rate,
minus the exact radial and angular offset. -/
theorem kerr_circular_metric_norm_complete_square {M a : ℝ} {y : Fin 4 → ℝ}
    (hM : 0 < M) (hr : 0 < y 1) (hθ : y 2 ∈ Ioo 0 π) (Ω : ℝ) :
    kerrCircularMetricNorm M a y Ω =
      kerrMetric M a y 3 3 * (Ω - kerrFrameDraggingRate M a y) ^ 2 -
        kerrD M a y * sin (y 2) ^ 2 / kerrMetric M a y 3 3 := by
  sorry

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
  sorry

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
  sorry

end Coelestis.GeneralRelativity
