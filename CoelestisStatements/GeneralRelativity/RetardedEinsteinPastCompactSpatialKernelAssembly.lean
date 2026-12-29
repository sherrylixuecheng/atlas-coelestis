import CoelestisStatements.GeneralRelativity.RetardedLinearizedEinsteinAssembly
import CoelestisStatements.GeneralRelativity.RetardedWaveSpatialKernelAssembly

/-!
# GR-09 · Exterior retarded wave and Einstein kernels for past-compact sources

In flat spacetime with light speed one, let the smooth past-compact source
have support in a common compact spatial set. At each exterior event, the
actual scalar retarded Green extension is given by the exact spatial
retardation kernel with coefficient `1/(4π)`. The unscaled kernel is
integrable. For an ordinary smooth symmetric covariant stress satisfying
raised conservation, the native retarded Einstein trace reversal obeys
the same component formula with coefficient `−4G`, in the implemented
signature `(+,-,-,-)`.

A single observation-adapted compact truncation agrees with the original
source on every sampled predecessor because the sampling map lies on
the past light cone. This allows the compact scalar result to be used at
the chosen event. Native smooth past-compact wave uniqueness identifies
the component solutions. The theorem keeps the exterior restriction;
the interior pole, far-zone replacement and radiation flux remain separate.
Catalogue id: GR-09.
-/

set_option autoImplicit false

open GeneralRelativity.Metrics.Linearized GeneralRelativity.CoordinateMetric
open Minkowski KleinGordon.Spacetime GreenOperator WaveEquation SpaceTime minkowskiMatrix
  TensorSpecies Tensor realLorentzTensor MeasureTheory
open scoped ContDiff

namespace Coelestis.GeneralRelativity

local notation "X" => SpaceTime 3
local notation "wave" => equation (d := 3) (V := ℝ) 0
local notation "rel" => causalRelation 3
local notation "localize" => Minkowski.smoothPastLocalization wave
local notation "green" => realRetardedGreenOperator (d := 3) 0

/-- The underlying smooth past-compact source in native time-space coordinates. -/
noncomputable def retardedPastCompactCoordinateSource (f : (wave).pastCompactFields rel)
    (t : ℝ) (x : Space 3) : ℝ :=
  (f.val : X → ℝ) ((coordinates 3).symm (t, x))

/-- Evaluation of the actual smooth past-compact retarded scalar extension
by the whole untruncated spatial source at an exterior observation event. -/
theorem retarded_wave_pastCompact_spatial_kernel_exterior
    (f : (wave).pastCompactFields rel) (K : Set (Space 3)) (hK : IsCompact K)
    (hSource : ∀ s y, y ∉ K → retardedPastCompactCoordinateSource f s y = 0)
    (t : ℝ) (x : Space 3) (hx : x ∉ K) :
    Integrable (fun y => retardedPastCompactCoordinateSource f (t - ‖y - x‖) y / ‖y - x‖) ∧
      ((localize).retardedSection green f : X → ℝ) ((coordinates 3).symm (t, x)) =
        (1 / (4 * Real.pi)) * ∫ y in K,
          retardedPastCompactCoordinateSource f (t - ‖y - x‖) y / ‖y - x‖ := by
  sorry

/-- The actual retarded metric for a past-compact conserved stress has the exterior
spatial Green representation in each native covariant trace-reversed component. -/
theorem retarded_linearizedEinstein_pastCompact_spatial_kernel_exterior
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
        Integrable (fun y =>
          linearizedStressComponent T i j ((coordinates 3).symm (t - ‖y - x‖, y)) / ‖y - x‖) ∧
        P.traceReversed.hComp ((coordinates 3).symm (t, x)) i j =
          (-4 * G) * ∫ y in K,
            linearizedStressComponent T i j ((coordinates 3).symm (t - ‖y - x‖, y)) / ‖y - x‖) ∧
      ∀ Q : MetricPerturbation 3,
        (∀ i j, ContDiff ℝ ∞ (fun x => Q.traceReversed.hComp x i j)) →
        (∀ i j, (causalRelation 3).IsPastCompact (tsupport (fun x => Q.traceReversed.hComp x i j))) →
        (∀ x j, IsLorenzGauge Q x j) →
        (∀ x i j, linearizedEinstein Q x i j = (8 * Real.pi * G) * linearizedStressComponent T i j x) →
        Q = P := by
  sorry

end Coelestis.GeneralRelativity
