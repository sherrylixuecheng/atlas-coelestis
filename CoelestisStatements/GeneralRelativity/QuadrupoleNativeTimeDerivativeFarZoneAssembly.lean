import CoelestisStatements.GeneralRelativity.QuadrupoleNativeFarZoneAssembly
import CoelestisStatements.GeneralRelativity.RetardedEinsteinTimeDerivativeKernelAssembly

/-!
# GR-09 · Quantified time derivative of the native far-zone quadrupole metric

In flat spacetime of implemented signature `(+,-,-,-)` and light speed
one, take a smooth past-compact symmetric conserved covariant stress.
Its common compact spatial source lies within radius `R`, and the observer
has radius `r > R`. A uniform bound `B` and temporal Lipschitz constant
`L` apply to the time derivatives of the spatial covariant components.

The actual time derivative of the radius-scaled trace reversal differs
from the common-time third energy moment with coefficient `−2G` by at
most `4|G| vol(K) [B R/(r−R) + L R]` per component. The TT estimate
uses the same error times the appropriate absolute projection row sum.

The covariant time-derivative stress inherits regularity, causal support
and conservation. Observation-time differentiation of the exact kernel
identifies the corresponding exterior fields. Differentiation of the
actual compact spatial energy moment identifies the moment of the
differentiated stress with the first derivative of the original moment.
The existing native far-zone estimates then apply to the differentiated
stress. No radiation flux law is used.
Catalogue id: GR-09.
-/

set_option autoImplicit false

open GeneralRelativity.Metrics.Linearized GeneralRelativity.CoordinateMetric
open Minkowski KleinGordon.Spacetime SpaceTime minkowskiMatrix TensorSpecies Tensor
  realLorentzTensor MeasureTheory Set Filter
open scoped ContDiff NNReal Topology

namespace Coelestis.GeneralRelativity

local notation "X" => SpaceTime 3
local notation "Y" => Fin 3 → ℝ
local notation "I" => Fin 1 ⊕ Fin 3
local notation "τ" => (Sum.inl (0 : Fin 1) : I)

/-- Component error for the actual observation-time derivative of the native metric. -/
theorem retarded_linearizedEinstein_quadrupole_time_derivative_component_bound
    (G : ℝ) (T : SpaceTime 3 → ℝT[3, .down, .down])
    (hSmooth : ∀ i j, ContDiff ℝ ∞ (linearizedStressComponent T i j))
    (hSymm : ∀ i j x, linearizedStressComponent T i j x = linearizedStressComponent T j i x)
    (hPast : (causalRelation 3).IsPastCompact (tsupport T))
    (hConserved : ∀ j x, ∑ i, (η i i : ℝ) * ∂_ i (linearizedStressComponent T i j) x = 0)
    (K : Set (Space 3)) (hK : IsCompact K)
    (hSource : ∀ s y, y ∉ K → T ((coordinates 3).symm (s, y)) = 0)
    (n : QuadrupoleDirection) (R r B t : ℝ) (L : ℝ≥0)
    (hR : 0 ≤ R) (hr : R < r) (hB : 0 ≤ B)
    (hRadius : ∀ y ∈ K, ‖y‖ ≤ R)
    (hAmplitude : ∀ i j s y, y ∈ K →
      |∂_ τ (linearizedStressComponent T (Sum.inr i) (Sum.inr j))
        ((coordinates 3).symm (s, y))| ≤ B)
    (hTime : ∀ i j y, y ∈ K → LipschitzWith L (fun s =>
      ∂_ τ (linearizedStressComponent T (Sum.inr i) (Sum.inr j)) ((coordinates 3).symm (s, y)))) :
    ∃ P : MetricPerturbation 3,
      (∀ i j, ContDiff ℝ ∞ (fun p => P.traceReversed.hComp p i j)) ∧
      (∀ i j, tsupport (fun p => P.traceReversed.hComp p i j) ⊆
        (causalRelation 3).causalFuture (tsupport T)) ∧
      (∀ p j, IsLorenzGauge P p j) ∧
      (∀ p i j, linearizedEinstein P p i j = (8 * Real.pi * G) * linearizedStressComponent T i j p) ∧
      ∀ i j : Fin 3,
        |r * deriv (fun s => P.traceReversed.hComp
            ((coordinates 3).symm (s, quadrupoleNativeObserver n r)) (Sum.inr i) (Sum.inr j)) t +
          2 * G * deriv (deriv (deriv (quadrupoleNativeEnergyMoment T i j))) (t - r)| ≤
            4 * |G| * (volume K).toReal * (B * R / (r - R) + (L : ℝ) * R)
 := by
  sorry

/-- Transverse-traceless error for the actual time derivative of the native metric. -/
theorem retarded_linearizedEinstein_quadrupole_time_derivative_tt_bound
    (G : ℝ) (T : SpaceTime 3 → ℝT[3, .down, .down])
    (hSmooth : ∀ i j, ContDiff ℝ ∞ (linearizedStressComponent T i j))
    (hSymm : ∀ i j x, linearizedStressComponent T i j x = linearizedStressComponent T j i x)
    (hPast : (causalRelation 3).IsPastCompact (tsupport T))
    (hConserved : ∀ j x, ∑ i, (η i i : ℝ) * ∂_ i (linearizedStressComponent T i j) x = 0)
    (K : Set (Space 3)) (hK : IsCompact K)
    (hSource : ∀ s y, y ∉ K → T ((coordinates 3).symm (s, y)) = 0)
    (n : QuadrupoleDirection) (R r B t : ℝ) (L : ℝ≥0)
    (hR : 0 ≤ R) (hr : R < r) (hB : 0 ≤ B)
    (hRadius : ∀ y ∈ K, ‖y‖ ≤ R)
    (hAmplitude : ∀ i j s y, y ∈ K →
      |∂_ τ (linearizedStressComponent T (Sum.inr i) (Sum.inr j))
        ((coordinates 3).symm (s, y))| ≤ B)
    (hTime : ∀ i j y, y ∈ K → LipschitzWith L (fun s =>
      ∂_ τ (linearizedStressComponent T (Sum.inr i) (Sum.inr j)) ((coordinates 3).symm (s, y)))) :
    ∃ P : MetricPerturbation 3,
      (∀ i j, ContDiff ℝ ∞ (fun p => P.traceReversed.hComp p i j)) ∧
      (∀ i j, tsupport (fun p => P.traceReversed.hComp p i j) ⊆
        (causalRelation 3).causalFuture (tsupport T)) ∧
      (∀ p j, IsLorenzGauge P p j) ∧
      (∀ p i j, linearizedEinstein P p i j = (8 * Real.pi * G) * linearizedStressComponent T i j p) ∧
      ∀ i j : Fin 3,
        |r * deriv (fun s => quadrupoleTT n (fun k l =>
            P.traceReversed.hComp ((coordinates 3).symm (s, quadrupoleNativeObserver n r))
              (Sum.inr k) (Sum.inr l)) i j) t +
          2 * G * quadrupoleTT n (fun k l =>
            deriv (deriv (deriv (quadrupoleNativeEnergyMoment T k l))) (t - r)) i j| ≤
          quadrupoleNativeTTWeight n i j *
            (4 * |G| * (volume K).toReal * (B * R / (r - R) + (L : ℝ) * R))
 := by
  sorry

end Coelestis.GeneralRelativity
