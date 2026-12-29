import Coelestis.GeneralRelativity.QuadrupoleNativeTimeDerivativeFarZoneAssembly
import Mathlib.Tactic

/-! # GR-09 · Known time derivatives for an axis TT projection and native vacuum -/

set_option autoImplicit false

open Coelestis.GeneralRelativity GeneralRelativity.Metrics.Linearized
  GeneralRelativity.CoordinateMetric
open Minkowski KleinGordon.Spacetime SpaceTime minkowskiMatrix realLorentzTensor
  MeasureTheory
open scoped ContDiff NNReal

private abbrev X := SpaceTime 3
private abbrev I := Fin 1 ⊕ Fin 3
local notation "τ" => (Sum.inl (0 : Fin 1) : I)

private def axis : QuadrupoleDirection :=
  ⟨fun k => if k = 0 then 1 else 0, by norm_num [Fin.sum_univ_three]⟩

private def affineTransverse (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if i = 1 ∧ j = 1 then 2 * s else 0

/-- The transverse 11 entry of the TT-projected affine input has known
unit time derivative along the first spatial axis. -/
example : deriv (fun s => quadrupoleTT axis (affineTransverse s) 1 1) 3 = 1 := by
  have hEq : (fun s => quadrupoleTT axis (affineTransverse s) 1 1) = fun s => s := by
    funext s
    norm_num [quadrupoleTT, quadrupoleTransverse, affineTransverse, axis, Matrix.mul_apply,
      Matrix.trace, Matrix.diag, Matrix.one_apply, Matrix.vecMulVec_apply, Fin.sum_univ_three] <;> ring
  rw [hEq]
  exact (hasDerivAt_id' (3 : ℝ)).deriv

private noncomputable def sourceBall : Set (Space 3) := Metric.closedBall 0 1

private def vacuum : X → ℝT[3, .down, .down] := 0

private lemma vacuum_component (i j : I) : linearizedStressComponent vacuum i j = fun _ => 0 := by
  funext p
  simp [linearizedStressComponent, vacuum]

private lemma vacuum_moment (i j : Fin 3) : quadrupoleNativeEnergyMoment vacuum i j = fun _ => 0 := by
  funext t
  simp [quadrupoleNativeEnergyMoment, quadrupoleEnergyMoment, quadrupoleNativeStress, vacuum_component]

/-- With a positive enclosing radius and an exterior native observer,
vacuum gives zero time derivative of the actual TT response. -/
example : ∃ P : MetricPerturbation 3, (∀ p j, IsLorenzGauge P p j) ∧
    deriv (fun s => quadrupoleTT axis (fun k l =>
      P.traceReversed.hComp ((coordinates 3).symm (s, quadrupoleNativeObserver axis 3))
        (Sum.inr k) (Sum.inr l)) 1 1) 2 = 0 := by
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
  have hTimeZero (i j : I) (p : X) : ∂_ τ (linearizedStressComponent vacuum i j) p = 0 := by
    rw [vacuum_component]
    exact SpaceTime.deriv_const_at _ _ _
  obtain ⟨P, _, _, hGauge, _, hErr⟩ :=
    retarded_linearizedEinstein_quadrupole_time_derivative_tt_bound 1 vacuum hSmooth hSymm hPast
      hConserved sourceBall (isCompact_closedBall _ _) (by intros; rfl) axis 1 3 0 2 0
      (by norm_num) (by norm_num) (by norm_num) hRadius
      (by simp [hTimeZero]) (by simp [hTimeZero])
  refine ⟨P, hGauge, ?_⟩
  let A (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun k l =>
    P.traceReversed.hComp ((coordinates 3).symm (s, quadrupoleNativeObserver axis 3))
      (Sum.inr k) (Sum.inr l)
  have hNoMoment : ((fun k l => deriv (deriv (deriv (quadrupoleNativeEnergyMoment vacuum k l))) (2 - 3)) :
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
  change |3 * deriv (fun s => quadrupoleTT axis (A s) 1 1) 2 + 2 * 1 *
    quadrupoleTT axis (0 : Matrix (Fin 3) (Fin 3) ℝ) 1 1| ≤ _ at h
  change deriv (fun s => quadrupoleTT axis (A s) 1 1) 2 = 0
  have hAbs : |3 * deriv (fun s => quadrupoleTT axis (A s) 1 1) 2| ≤ 0 := by
    simpa only [hTTZeroEntry, NNReal.coe_zero, zero_mul, mul_zero, zero_div, add_zero] using h
  have hZero : 3 * deriv (fun s => quadrupoleTT axis (A s) 1 1) 2 = 0 :=
    abs_eq_zero.mp (le_antisymm hAbs (abs_nonneg _))
  exact (mul_eq_zero.mp hZero).resolve_left (by norm_num)
