import CoelestisStatements.GeneralRelativity.RetardedEinsteinPastCompactSpatialKernelAssembly
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# GR-09 · Time derivatives of the exterior retarded wave and Einstein kernels

On flat spacetime with light speed one, for a smooth past-compact source
with common compact spatial support, differentiate the actual exterior
retarded field in observation time. The spatial integral has the same
retarded delay and inverse distance, with the native time derivative of
the source in its numerator. The scalar coefficient is `1/(4π)`. For
ordinary symmetric covariant stress with raised conservation, the native
trace-reversed metric in Lorenz gauge has coefficient `−4G` in the
implemented signature `(+,-,-,-)`.

At a fixed exterior point the distance is independent of time and
strictly positive on the source region. Joint continuity bounds the
derivative kernel on a compact time neighborhood times the compact
source region. The resulting integrable bound justifies differentiation
under the restricted volume integral. No wave-zone approximation or
radiation flux law is used.
Catalogue id: GR-09.
-/

set_option autoImplicit false

open GeneralRelativity.Metrics.Linearized GeneralRelativity.CoordinateMetric
open Minkowski KleinGordon.Spacetime GreenOperator SpaceTime minkowskiMatrix realLorentzTensor
  MeasureTheory Set Filter
open scoped ContDiff Topology

namespace Coelestis.GeneralRelativity

local notation "X" => SpaceTime 3
local notation "wave" => equation (d := 3) (V := ℝ) 0
local notation "rel" => causalRelation 3
local notation "localize" => Minkowski.smoothPastLocalization wave
local notation "green" => realRetardedGreenOperator (d := 3) 0

/-- The time derivative of the actual scalar retarded extension at an
exterior point is the retarded integral of the source time derivative. -/
theorem retarded_wave_pastCompact_spatial_kernel_hasDerivAt
    (f : (wave).pastCompactFields rel) (K : Set (Space 3)) (hK : IsCompact K)
    (hSource : ∀ s y, y ∉ K → retardedPastCompactCoordinateSource f s y = 0)
    (t : ℝ) (x : Space 3) (hx : x ∉ K) :
    HasDerivAt
      (fun s => ((localize).retardedSection green f : X → ℝ) ((coordinates 3).symm (s, x)))
      ((1 / (4 * Real.pi)) * ∫ y in K, ∂_ (Sum.inl 0) (f.val : X → ℝ)
        ((coordinates 3).symm (t - ‖y - x‖, y)) / ‖y - x‖) t
 := by
  sorry

/-- Observation-time differentiation of the actual native trace-reversed
metric uses the time derivative of the ordinary covariant stress. -/
theorem retarded_linearizedEinstein_spatial_kernel_hasDerivAt
    (G : ℝ) (T : SpaceTime 3 → ℝT[3, .down, .down])
    (hSmooth : ∀ i j, ContDiff ℝ ∞ (linearizedStressComponent T i j))
    (hSymm : ∀ i j x, linearizedStressComponent T i j x = linearizedStressComponent T j i x)
    (hPast : (causalRelation 3).IsPastCompact (tsupport T))
    (hConserved : ∀ j x, ∑ i, (η i i : ℝ) * ∂_ i (linearizedStressComponent T i j) x = 0)
    (K : Set (Space 3)) (hK : IsCompact K)
    (hSource : ∀ s y, y ∉ K → T ((coordinates 3).symm (s, y)) = 0) :
    ∃ P : MetricPerturbation 3,
      (∀ i j, ContDiff ℝ ∞ (fun x => P.hComp x i j)) ∧
      (∀ i j, ContDiff ℝ ∞ (fun x => P.traceReversed.hComp x i j)) ∧
      (∀ i j, tsupport (fun x => P.traceReversed.hComp x i j) ⊆
        (causalRelation 3).causalFuture (tsupport T)) ∧
      (∀ x j, IsLorenzGauge P x j) ∧
      (∀ x i j, minkowskiDalembertian (fun y => P.traceReversed.hComp y i j) x =
        (-16 * Real.pi * G) * linearizedStressComponent T i j x) ∧
      (∀ x i j, linearizedEinstein P x i j = (8 * Real.pi * G) * linearizedStressComponent T i j x) ∧
      (∀ t x, x ∉ K → ∀ i j,
        HasDerivAt
          (fun s => P.traceReversed.hComp ((coordinates 3).symm (s, x)) i j)
          ((-4 * G) * ∫ y in K, ∂_ (Sum.inl 0) (linearizedStressComponent T i j)
            ((coordinates 3).symm (t - ‖y - x‖, y)) / ‖y - x‖) t) ∧
      ∀ Q : MetricPerturbation 3,
        (∀ i j, ContDiff ℝ ∞ (fun x => Q.traceReversed.hComp x i j)) →
        (∀ i j, (causalRelation 3).IsPastCompact (tsupport (fun x => Q.traceReversed.hComp x i j))) →
        (∀ x j, IsLorenzGauge Q x j) →
        (∀ x i j, linearizedEinstein Q x i j = (8 * Real.pi * G) * linearizedStressComponent T i j x) →
        Q = P
 := by
  sorry

end Coelestis.GeneralRelativity
