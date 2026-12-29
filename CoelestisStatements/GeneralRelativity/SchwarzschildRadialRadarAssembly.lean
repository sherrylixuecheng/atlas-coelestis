import CoelestisStatements.GeneralRelativity.GravitationalRedshiftShapiro
import CoelestisStatements.GeneralRelativity.KillingOrbits

/-!
# GR-20 · Exact radial Schwarzschild radar echo

In units `G = c = 1`, the radial null coordinate-time primitive in the Schwarzschild
exterior is `r + 2M log(r - 2M)`. The travel-time identity follows from the actual metric
null condition with fixed angular position and a chosen radial direction.

An emitting and receiving static observer at outer radius `rOuter` exchanges a signal
with a reflector at inner radius `rInner > 2M`. The incoming and outgoing legs are
constructed in affine coordinates with unit radial speed magnitude and meet at the same
reflection event. The return time is measured by the static outer observer's proper
clock. The result is for radial propagation.

Catalogue id: GR-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real Set

namespace Coelestis.GeneralRelativity

/-- A primitive of the inverse Schwarzschild lapse on the exterior. -/
noncomputable def schwarzschildRadialTimePrimitive (M r : ℝ) : ℝ :=
  r + 2 * M * Real.log (r - 2 * M)

/-- Exact coordinate-time difference along a monotone future radial exterior null segment.
Here `σ = 1` means outward and `σ = -1` means inward. -/
theorem schwarzschild_radial_null_coordinate_travel_time {M l r σ : ℝ}
    (hM : 0 < M) (hInterval : l < r) (hDirection : σ ^ 2 = 1)
    (q v : ℝ → Fin 4 → ℝ)
    (hExterior : ∀ s ∈ Icc l r, q s ∈ Lightlike.schU M)
    (hVelocity : ∀ s ∈ Icc l r, HasDerivAt q (v s) s)
    (hRadial : ∀ s ∈ Icc l r, v s 2 = 0 ∧ v s 3 = 0)
    (hFuture : ∀ s ∈ Icc l r, 0 ≤ v s 0)
    (hSense : ∀ s ∈ Icc l r, 0 ≤ σ * v s 1)
    (hNull : ∀ s ∈ Icc l r, ∑ i, ∑ j, Lightlike.schMetric M (q s) i j * v s i * v s j = 0) :
    q r 0 - q l 0 =
      σ * (schwarzschildRadialTimePrimitive M (q r 1) -
        schwarzschildRadialTimePrimitive M (q l 1)) := by
  sorry

/-- A radial, future-directed, affinely parametrized null segment in the Schwarzschild exterior. -/
def SchwarzschildRadialNullSegment (M d : ℝ) (q v a : ℝ → Fin 4 → ℝ) : Prop :=
  ∀ s ∈ Icc 0 d,
    q s ∈ Lightlike.schU M ∧ HasDerivAt q (v s) s ∧
    (∀ j, HasDerivAt (fun t => v t j) (a s j) s) ∧
    IsLoweredGeodesicAt (Lightlike.schMetric M) (q s) (v s) (a s) ∧
    (∑ i, ∑ j, Lightlike.schMetric M (q s) i j * v s i * v s j = 0) ∧
    0 < v s 0 ∧ v s 2 = 0 ∧ v s 3 = 0

/-- Along the static exterior observer's actual coordinate worldline, the metric proper-time
integral agrees with the static clock reading. -/
theorem schwarzschild_static_outer_observer_proper_time {M R : ℝ}
    (hM : 0 < M) (hR : 2 * M < R) (t₀ t₁ : ℝ) :
    let observer (t : ℝ) : Fin 4 → ℝ := ![t, R, π / 2, 0]
    let tangent : Fin 4 → ℝ := ![1, 0, 0, 0]
    let norm (t : ℝ) := ∑ i, ∑ j, Lightlike.schMetric M (observer t) i j * tangent i * tangent j
    (∀ t, observer t ∈ Lightlike.schU M ∧ HasDerivAt observer tangent t ∧
      norm t = -(1 - 2 * M / R) ∧ norm t < 0) ∧
    (∫ t in t₀..t₁, √(-norm t)) =
      staticProperTime (-(1 - 2 * M / R)) (t₁ - t₀) := by
  sorry

/-- Exact round-trip Schwarzschild radar time with actual affine incoming and outgoing legs.
The elapsed proper time is read on the static clock at the outer radius. -/
theorem schwarzschild_radial_radar_echo {M rInner rOuter : ℝ}
    (hM : 0 < M) (hInner : 2 * M < rInner) (hRadii : rInner < rOuter) :
    let d := rOuter - rInner
    let delay := 2 * (d + 2 * M * Real.log ((rOuter - 2 * M) / (rInner - 2 * M)))
    ∃ qIn vIn aIn qOut vOut aOut : ℝ → Fin 4 → ℝ,
      SchwarzschildRadialNullSegment M d qIn vIn aIn ∧
      SchwarzschildRadialNullSegment M d qOut vOut aOut ∧
      qIn 0 = ![0, rOuter, π / 2, 0] ∧
      qIn d = qOut 0 ∧ qOut 0 1 = rInner ∧
      qOut d = ![delay, rOuter, π / 2, 0] ∧
      staticProperTime (-(1 - 2 * M / rOuter)) (qOut d 0 - qIn 0 0) =
        √(1 - 2 * M / rOuter) * delay := by
  sorry

end Coelestis.GeneralRelativity
