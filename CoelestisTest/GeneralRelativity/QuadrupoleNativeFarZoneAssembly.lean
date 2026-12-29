import Coelestis.GeneralRelativity.QuadrupoleNativeFarZoneAssembly
import Mathlib.Tactic

/-! # GR-09 · Native far-zone and TT known answers along a Cartesian axis -/

set_option autoImplicit false

open Coelestis.GeneralRelativity GeneralRelativity.Metrics.Linearized
  GeneralRelativity.CoordinateMetric
open Minkowski KleinGordon.Spacetime SpaceTime minkowskiMatrix realLorentzTensor
  MeasureTheory
open scoped ContDiff NNReal

private abbrev X := SpaceTime 3
private abbrev I := Fin 1 ⊕ Fin 3

private def axis : QuadrupoleDirection :=
  ⟨fun k => if k = 0 then 1 else 0, by norm_num [Fin.sum_univ_three]⟩

/-- In the direction of the first coordinate axis, the transverse 11 row
of the TT operation has two nonzero coefficients of absolute size 1/2. -/
example : quadrupoleNativeTTWeight axis 1 1 = 1 := by
  norm_num [quadrupoleNativeTTWeight, quadrupoleTransverse, axis, Fin.sum_univ_three,
    Matrix.one_apply, Matrix.vecMulVec_apply]

private noncomputable def sourceBall : Set (Space 3) := Metric.closedBall 0 1

private def vacuum : X → ℝT[3, .down, .down] := 0

private lemma vacuum_component (i j : I) : linearizedStressComponent vacuum i j = fun _ => 0 := by
  funext p
  simp [linearizedStressComponent, vacuum]

private lemma vacuum_moment (i j : Fin 3) : quadrupoleNativeEnergyMoment vacuum i j = fun _ => 0 := by
  funext t
  simp [quadrupoleNativeEnergyMoment, quadrupoleEnergyMoment, quadrupoleNativeStress, vacuum_component]

set_option maxHeartbeats 800000 in
/-- With a positive source radius and a strictly exterior native observer,
zero stress gives zero transverse-traceless response. -/
example : ∃ P : MetricPerturbation 3, (∀ p j, IsLorenzGauge P p j) ∧
    quadrupoleTT axis (fun k l =>
      P.traceReversed.hComp ((coordinates 3).symm (2, quadrupoleNativeObserver axis 3))
        (Sum.inr k) (Sum.inr l)) 1 1 = 0 := by
  have hSmooth (i j : I) : ContDiff ℝ ∞ (linearizedStressComponent vacuum i j) := by
    rw [vacuum_component]
    exact contDiff_const
  have hSymm (i j : I) (p : X) :
      linearizedStressComponent vacuum i j p = linearizedStressComponent vacuum j i p := by
    rw [vacuum_component, vacuum_component]
  have hPast : (causalRelation 3).IsPastCompact (tsupport vacuum) := by
    rw [show tsupport vacuum = ∅ by simp [vacuum, tsupport]]
    exact CausalRelation.isPastCompact_empty _
  have hConserved (j : I) (p : X) :
      ∑ i, (η i i : ℝ) * ∂_ i (linearizedStressComponent vacuum i j) p = 0 := by
    simp [vacuum_component, SpaceTime.deriv]
  have hRadius (y : Space 3) (hy : y ∈ sourceBall) : ‖y‖ ≤ 1 := by
    simpa [sourceBall, Metric.mem_closedBall, dist_zero_right] using hy
  obtain ⟨P, _, _, hGauge, _, hErr⟩ :=
    retarded_linearizedEinstein_quadrupole_tt_bound 1 vacuum hSmooth hSymm hPast hConserved
      sourceBall (isCompact_closedBall _ _) (by intros; rfl) axis 1 3 0 2 0
      (by norm_num) (by norm_num) (by norm_num) hRadius
      (by simp [vacuum_component])
      (by simp [vacuum_component])
  refine ⟨P, hGauge, ?_⟩
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun k l =>
    P.traceReversed.hComp ((coordinates 3).symm (2, quadrupoleNativeObserver axis 3))
      (Sum.inr k) (Sum.inr l)
  have hNoMoment : ((fun k l => deriv (deriv (quadrupoleNativeEnergyMoment vacuum k l)) (2 - 3)) :
      Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    ext k l
    simp [vacuum_moment]
  have hTTZero : quadrupoleTT axis (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    simp only [quadrupoleTT, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero, zero_div,
      zero_smul, sub_zero]
  have hTTZeroEntry : quadrupoleTT axis (0 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 = 0 :=
    congrFun (congrFun hTTZero (1 : Fin 3)) (1 : Fin 3)
  have h := hErr 1 1
  rw [hNoMoment] at h
  change |3 * quadrupoleTT axis A 1 1 + 2 * 1 *
    quadrupoleTT axis (0 : Matrix (Fin 3) (Fin 3) ℝ) 1 1| ≤ _ at h
  change quadrupoleTT axis A 1 1 = 0
  have hAbs : |3 * quadrupoleTT axis A 1 1| ≤ 0 := by
    simpa only [hTTZeroEntry, NNReal.coe_zero, zero_mul, mul_zero, zero_div, add_zero] using h
  have hZero : 3 * quadrupoleTT axis A 1 1 = 0 :=
    abs_eq_zero.mp (le_antisymm hAbs (abs_nonneg _))
  exact (mul_eq_zero.mp hZero).resolve_left (by norm_num)
