import CoelestisStatements.Electromagnetism.RetardedPastCompactMaxwellAssembly
import CoelestisStatements.GeneralRelativity.LinearizedEinsteinLorenzWaveAssembly

/-!
# GR-09 · Native retarded linearized Einstein perturbation

On four-dimensional flat spacetime with light speed one and the implemented
Minkowski signature `(+,-,-,-)`, an ordinary symmetric conserved stress
tensor with smooth components and past-compact support has a smooth retarded
metric perturbation in vendor Lorenz gauge. The source is the covariant
stress itself. The trace-reversed metric solves `□h̄ = −16πG T`, so the
actual vendor linearized Einstein tensor is `8πG T`.

Construct raised trace-reversed columns with the verified retarded scalar
waves and their Lorenz divergence identity. Uniqueness gives symmetry, and
trace reversal converts the native covariant wave field into the actual
metric perturbation. Uniqueness is within smooth Lorenz-gauge perturbations
with past-compact trace-reversed components. The spatial Green-kernel
representation and radiation flux remain separate.
Catalogue id: GR-09.
-/

set_option autoImplicit false

open GeneralRelativity.Metrics.Linearized GeneralRelativity.CoordinateMetric
open Electromagnetism Minkowski KleinGordon.Spacetime GreenOperator WaveEquation
  SpaceTime minkowskiMatrix TensorSpecies Tensor realLorentzTensor
open scoped ContDiff

namespace Coelestis.GeneralRelativity

/-- The covariant stress component in the native Lorentz tensor basis. -/
noncomputable def linearizedStressComponent (T : SpaceTime 3 → ℝT[3, .down, .down])
    (i j : Fin 1 ⊕ Fin 3) (x : SpaceTime 3) : ℝ :=
  (Tensor.basis _).repr (T x) ![i, j]

/-- A smooth, past-compact, symmetric conserved stress sources a unique
smooth retarded native linearized Einstein perturbation in Lorenz gauge. -/
theorem retarded_linearizedEinstein_exists_unique
    (G : ℝ) (T : SpaceTime 3 → ℝT[3, .down, .down])
    (hSmooth : ∀ i j, ContDiff ℝ ∞ (linearizedStressComponent T i j))
    (hSymm : ∀ i j x, linearizedStressComponent T i j x = linearizedStressComponent T j i x)
    (hPast : (causalRelation 3).IsPastCompact (tsupport T))
    (hConserved : ∀ j x, ∑ i, (η i i : ℝ) * ∂_ i (linearizedStressComponent T i j) x = 0) :
    ∃ P : MetricPerturbation 3,
      (∀ i j, ContDiff ℝ ∞ (fun x => P.hComp x i j)) ∧
      (∀ i j, ContDiff ℝ ∞ (fun x => P.traceReversed.hComp x i j)) ∧
      (∀ i j, tsupport (fun x => P.traceReversed.hComp x i j) ⊆
        (causalRelation 3).causalFuture (tsupport T)) ∧
      (∀ x j, IsLorenzGauge P x j) ∧
      (∀ x i j, minkowskiDalembertian (fun y => P.traceReversed.hComp y i j) x =
        (-16 * Real.pi * G) * linearizedStressComponent T i j x) ∧
      (∀ x i j, linearizedEinstein P x i j = (8 * Real.pi * G) * linearizedStressComponent T i j x) ∧
      ∀ Q : MetricPerturbation 3,
        (∀ i j, ContDiff ℝ ∞ (fun x => Q.traceReversed.hComp x i j)) →
        (∀ i j, (causalRelation 3).IsPastCompact (tsupport (fun x => Q.traceReversed.hComp x i j))) →
        (∀ x j, IsLorenzGauge Q x j) →
        (∀ x i j, linearizedEinstein Q x i j = (8 * Real.pi * G) * linearizedStressComponent T i j x) →
        Q = P := by
  sorry

end Coelestis.GeneralRelativity
