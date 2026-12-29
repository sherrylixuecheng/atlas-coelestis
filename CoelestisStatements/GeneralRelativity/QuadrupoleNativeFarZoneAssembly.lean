import CoelestisStatements.GeneralRelativity.RetardedEinsteinPastCompactSpatialKernelAssembly
import CoelestisStatements.GeneralRelativity.QuadrupoleStressMomentAssembly
import CoelestisStatements.GeneralRelativity.QuadrupoleRetardedKernelBoundAssembly

/-!
# GR-09 · Quantified far-zone quadrupole approximation of the native metric

In flat spacetime with implemented signature `(+,-,-,-)` and light speed
one, take a smooth, past-compact, symmetric conserved covariant stress.
A common compact spatial region lies within radius `R` of the origin.
For an observer at radius `r > R`, uniform spatial-component amplitude
`B` and temporal Lipschitz constant `L` bound the error in replacing the
exact retarded metric kernel by the common time `t−r`. The component
quadrupole coefficient is `−2G/r` in the implemented convention.

The estimate for the radius-scaled trace reversal has independent terms
`B R/(r−R)` and `L R`, multiplied by spatial volume and `4|G|`.
The second term controls variation across the source light-crossing
time and persists at increasing radius with fixed source and bounds.
The transverse-traceless estimate multiplies this component error by the
explicit row sum of absolute projection coefficients. The proof transports
the native spatial measure and raised conservation to Cartesian coordinates,
then uses the exact exterior metric kernel and the stress second-moment
identity. The radiation flux law remains separate.
Catalogue id: GR-09.
-/

set_option autoImplicit false

open GeneralRelativity.Metrics.Linearized GeneralRelativity.CoordinateMetric
open Minkowski KleinGordon.Spacetime SpaceTime minkowskiMatrix realLorentzTensor
  MeasureTheory Set
open scoped ContDiff NNReal

namespace Coelestis.GeneralRelativity

local notation "X" => SpaceTime 3
local notation "Y" => Fin 3 → ℝ
local notation "I" => Fin 1 ⊕ Fin 3

/-- A covariant native stress component evaluated in Cartesian time and space. -/
noncomputable def quadrupoleNativeStress (T : X → ℝT[3, .down, .down]) (i j : I)
    (s : ℝ) (y : Y) : ℝ :=
  linearizedStressComponent T i j ((coordinates 3).symm (s, (Space.equivPi 3).symm y))

/-- The energy second moment of the ordinary native stress in Cartesian space. -/
noncomputable def quadrupoleNativeEnergyMoment (T : X → ℝT[3, .down, .down])
    (i j : Fin 3) : ℝ → ℝ :=
  quadrupoleEnergyMoment (quadrupoleNativeStress T (Sum.inl 0) (Sum.inl 0)) i j

/-- Native position at the specified radius along a Cartesian unit direction. -/
noncomputable def quadrupoleNativeObserver (n : QuadrupoleDirection) (r : ℝ) : Space 3 :=
  r • (Space.equivPi 3).symm n.1

/-- Sum of absolute coefficients in one entry of the spatial TT projection. -/
noncomputable def quadrupoleNativeTTWeight (n : QuadrupoleDirection) (i j : Fin 3) : ℝ :=
  let projection := quadrupoleTransverse n
  ∑ k, ∑ l, |projection i k * projection l j - projection i j * projection l k / 2|

/-- The component error of the common-time energy quadrupole approximation to the native retarded metric. -/
theorem retarded_linearizedEinstein_quadrupole_component_bound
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
      |linearizedStressComponent T (Sum.inr i) (Sum.inr j) ((coordinates 3).symm (s, y))| ≤ B)
    (hTime : ∀ i j y, y ∈ K → LipschitzWith L
      (fun s => linearizedStressComponent T (Sum.inr i) (Sum.inr j) ((coordinates 3).symm (s, y)))) :
    ∃ P : MetricPerturbation 3,
      (∀ i j, ContDiff ℝ ∞ (fun p => P.traceReversed.hComp p i j)) ∧
      (∀ i j, tsupport (fun p => P.traceReversed.hComp p i j) ⊆
        (causalRelation 3).causalFuture (tsupport T)) ∧
      (∀ p j, IsLorenzGauge P p j) ∧
      (∀ p i j, linearizedEinstein P p i j = (8 * Real.pi * G) * linearizedStressComponent T i j p) ∧
      ∀ i j : Fin 3,
        |r * P.traceReversed.hComp ((coordinates 3).symm (t, quadrupoleNativeObserver n r))
            (Sum.inr i) (Sum.inr j) +
          2 * G * deriv (deriv (quadrupoleNativeEnergyMoment T i j)) (t - r)| ≤
            4 * |G| * (volume K).toReal * (B * R / (r - R) + (L : ℝ) * R)
 := by
  sorry

/-- The same radius-scaled error in the native metric after the actual spatial TT projection. -/
theorem retarded_linearizedEinstein_quadrupole_tt_bound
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
      |linearizedStressComponent T (Sum.inr i) (Sum.inr j) ((coordinates 3).symm (s, y))| ≤ B)
    (hTime : ∀ i j y, y ∈ K → LipschitzWith L
      (fun s => linearizedStressComponent T (Sum.inr i) (Sum.inr j) ((coordinates 3).symm (s, y)))) :
    ∃ P : MetricPerturbation 3,
      (∀ i j, ContDiff ℝ ∞ (fun p => P.traceReversed.hComp p i j)) ∧
      (∀ i j, tsupport (fun p => P.traceReversed.hComp p i j) ⊆
        (causalRelation 3).causalFuture (tsupport T)) ∧
      (∀ p j, IsLorenzGauge P p j) ∧
      (∀ p i j, linearizedEinstein P p i j = (8 * Real.pi * G) * linearizedStressComponent T i j p) ∧
      ∀ i j : Fin 3,
        |r * quadrupoleTT n (fun k l =>
            P.traceReversed.hComp ((coordinates 3).symm (t, quadrupoleNativeObserver n r))
              (Sum.inr k) (Sum.inr l)) i j +
          2 * G * quadrupoleTT n (fun k l =>
            deriv (deriv (quadrupoleNativeEnergyMoment T k l)) (t - r)) i j| ≤
          quadrupoleNativeTTWeight n i j *
            (4 * |G| * (volume K).toReal * (B * R / (r - R) + (L : ℝ) * R))
 := by
  sorry

end Coelestis.GeneralRelativity
