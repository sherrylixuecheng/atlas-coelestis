import CoelestisStatements.GeneralRelativity.RetardedLinearizedEinsteinAssembly
import CoelestisStatements.GeneralRelativity.RetardedWaveSpatialKernelAssembly

/-!
# GR-09 · Exterior spatial kernel of the native linearized Einstein solution

On flat spacetime with implemented signature `(+,-,-,-)` and light speed
one, take an ordinary smooth symmetric covariant stress with raised
conservation, compact spacetime support and spatial support contained in a
common compact set. At exterior observers, the native Lorenz-gauge
trace reversal is the exact retarded spatial stress integral with
coefficient `−4G`. The unscaled component kernel is integrable even at
`G = 0`.

Smooth past-compact wave uniqueness identifies each native trace-reversed
component with `−16πG` times the real scalar retarded Green response. Its
exterior kernel supplies the factor `1/(4π)`. Uniqueness of the metric
uses smooth past-compact trace-reversed components in Lorenz gauge. The
singular interior kernel, noncompact stress sources, the far-zone
approximation and radiation flux remain separate.
Catalogue id: GR-09.
-/

set_option autoImplicit false

open GeneralRelativity.Metrics.Linearized GeneralRelativity.CoordinateMetric
open Minkowski KleinGordon.Spacetime GreenOperator WaveEquation SpaceTime minkowskiMatrix
  TensorSpecies Tensor realLorentzTensor MeasureTheory
open scoped ContDiff

namespace Coelestis.GeneralRelativity

/-- The actual retarded metric for a compact conserved stress has the exterior
spatial Green representation in each native covariant trace-reversed component. -/
theorem retarded_linearizedEinstein_spatial_kernel_exterior
    (G : ℝ) (T : SpaceTime 3 → ℝT[3, .down, .down])
    (hSmooth : ∀ i j, ContDiff ℝ ∞ (linearizedStressComponent T i j))
    (hSymm : ∀ i j x, linearizedStressComponent T i j x = linearizedStressComponent T j i x)
    (hCompact : HasCompactSupport T)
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
        Q = P
 := by
  sorry

end Coelestis.GeneralRelativity
