import Coelestis.QuantumFieldTheory.ElitzurRadialMomentParent
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# QF-29 · Marked-site invariance of the radial Higgs weak accumulation laws

On the noncompact radial lift, bounded continuous Haar-centred expectations
determine invariance under every rotation at the marked site. Coordinate first
moments pass to the two successive weak limits. The invariant limiting laws
therefore obey the Haar projection identity for integrable observables,
including radius times a Haar-centred bounded continuous angular probe.
QF-29.12–13. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set YangMills YangMills.Strong
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContinuousMap

namespace Coelestis.QuantumFieldTheory

local notation "Ω" g => RadialHiggsLiftSpace g

private theorem radialRotation_joint_continuous (g : GaugeGroup) :
    Continuous (fun p : g.image × Ω g => radialHiggsLiftRotation p.1 p.2) := by
  change Continuous (fun p : g.image × Ω g =>
    ((p.1 * p.2.1.1, p.2.1.2), p.2.2))
  fun_prop

private theorem radialRotation_continuous {g : GaugeGroup} (b : g.image) :
    Continuous (radialHiggsLiftRotation b) :=
  (radialRotation_joint_continuous g).comp (continuous_const.prodMk continuous_id)

private theorem radialRotation_mul {g : GaugeGroup} (a b : g.image) (x : Ω g) :
    radialHiggsLiftRotation a (radialHiggsLiftRotation b x) = radialHiggsLiftRotation (a * b) x := by
  simp [radialHiggsLiftRotation, mul_assoc]

set_option maxHeartbeats 500000 in
/-- On the radial lift, annihilation of all bounded continuous Haar-centred
probes forces measure invariance under every marked-site rotation. -/
theorem radial_higgs_lift_invariant_of_centered {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (ω : ProbabilityMeasure (RadialHiggsLiftSpace g))
    (hCentered : ∀ A : RadialHiggsLiftSpace g →ᵇ ℝ,
      (∀ x, (∫ a, A (radialHiggsLiftRotation a x) ∂ν) = 0) →
        (∫ x, A x ∂(ω : Measure (RadialHiggsLiftSpace g))) = 0) :
    ∀ a : g.image, MeasurePreserving (radialHiggsLiftRotation a)
      (ω : Measure (RadialHiggsLiftSpace g)) (ω : Measure (RadialHiggsLiftSpace g)) := by
  intro b
  let μ : Measure (Ω g) := ω
  let R := radialHiggsLiftRotation b
  have hR : Continuous R := radialRotation_continuous b
  refine ⟨hR.measurable, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro A
  let A' := A.compContinuous (⟨R, hR⟩ : C(Ω g, Ω g))
  have hA' (x : Ω g) : A' x = A (R x) := rfl
  have hDiff (x : Ω g) : (∫ a, (A' - A) (radialHiggsLiftRotation a x) ∂ν) = 0 := by
    simp only [sub_apply, hA']
    have h1 : Integrable (fun a => A (R (radialHiggsLiftRotation a x))) ν := by
      let S : C(g.image, Ω g) :=
        ⟨fun a => R (radialHiggsLiftRotation a x),
          hR.comp ((radialRotation_joint_continuous g).comp (continuous_id.prodMk continuous_const))⟩
      exact BoundedContinuousFunction.integrable ν (A.compContinuous S)
    have h2 : Integrable (fun a => A (radialHiggsLiftRotation a x)) ν := by
      let S : C(g.image, Ω g) :=
        ⟨fun a => radialHiggsLiftRotation a x,
          (radialRotation_joint_continuous g).comp (continuous_id.prodMk continuous_const)⟩
      exact BoundedContinuousFunction.integrable ν (A.compContinuous S)
    rw [integral_sub h1 h2]
    simp only [R, radialRotation_mul]
    have hMove := integral_mul_left_eq_self (μ := ν) (fun a => A (radialHiggsLiftRotation a x)) b
    rw [hMove, sub_self]
  have hZero := hCentered (A' - A) hDiff
  have hInA' : Integrable A' μ := BoundedContinuousFunction.integrable μ A'
  have hInA : Integrable A μ := BoundedContinuousFunction.integrable μ A
  have hEq : (∫ x, A' x ∂μ) = ∫ x, A x ∂μ := by
    change (∫ x, A' x - A x ∂μ) = 0 at hZero
    rw [integral_sub hInA' hInA] at hZero
    exact sub_eq_zero.mp hZero
  change (∫ x, A x ∂(μ.map R)) = ∫ x, A x ∂μ
  rw [integral_map hR.measurable.aemeasurable A.continuous.aestronglyMeasurable]
  exact hEq

private theorem weak_radial_moment_le {g : GaugeGroup}
    (states : ℕ → ProbabilityMeasure (Ω g)) (ω : ProbabilityMeasure (Ω g))
    (hLim : Tendsto states atTop (𝓝 ω)) (k : ℕ) (C : ℝ≥0)
    (hC : ∀ j, (∫⁻ x : Ω g, ENNReal.ofReal |x.2 k| ∂(states j : Measure (Ω g))) ≤ C) :
    (∫⁻ x : Ω g, ENNReal.ofReal |x.2 k| ∂(ω : Measure (Ω g))) ≤ C := by
  have hCont : Continuous (fun x : Ω g => |x.2 k|) :=
    ((continuous_apply k).comp continuous_snd).abs
  have hL := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    hCont (fun _ => abs_nonneg _) (fun _ hU => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hLim hU)
  refine hL.trans ?_
  have hEv : (fun j => ∫⁻ x : Ω g, ENNReal.ofReal |x.2 k| ∂(states j : Measure (Ω g))) ≤ᶠ[atTop]
      fun _ => (C : ℝ≥0∞) := Eventually.of_forall hC
  simpa only [liminf_const] using (liminf_le_liminf hEv)

private theorem radial_lift_integral_eq_average {g : GaugeGroup}
    (ν : Measure g.image) [IsProbabilityMeasure ν] (μ : Measure (Ω g)) [IsProbabilityMeasure μ]
    (hInv : ∀ b : g.image, MeasurePreserving (radialHiggsLiftRotation b) μ μ)
    (A : (Ω g) → ℝ) (hA : Integrable A μ) :
    (∫ x, A x ∂μ) = ∫ x, (∫ b, A (radialHiggsLiftRotation b x) ∂ν) ∂μ := by
  let act : MulAction g.image (Ω g) :=
    { smul := radialHiggsLiftRotation
      one_smul := fun x => by change radialHiggsLiftRotation (1 : g.image) x = x; simp [radialHiggsLiftRotation]
      mul_smul := fun a b x => (radialRotation_mul a b x).symm }
  have hM : Measurable (Function.uncurry (radialHiggsLiftRotation (g := g))) :=
    (radialRotation_joint_continuous g).measurable
  have hSkew : MeasurePreserving (fun p : g.image × Ω g =>
      (p.1, radialHiggsLiftRotation p.1 p.2)) (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product hM (Eventually.of_forall fun b => (hInv b).map_eq)
  have hAction : MeasurePreserving (fun p : g.image × Ω g =>
      radialHiggsLiftRotation p.1 p.2) (ν.prod μ) μ :=
    (measurePreserving_snd (μ := ν) (ν := μ)).comp hSkew
  have hJoint : Integrable (fun p : g.image × Ω g => A (radialHiggsLiftRotation p.1 p.2))
      (ν.prod μ) := hAction.integrable_comp_of_integrable hA
  exact haar_localGauge_expectation_eq_average ν μ A hInv hJoint

private theorem centered_radial_angular {g : GaugeGroup}
    (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant]
    (μ : Measure (Ω g)) [IsProbabilityMeasure μ]
    (hInv : ∀ b : g.image, MeasurePreserving (radialHiggsLiftRotation b) μ μ)
    (k : ℕ) (hRadial : Integrable (fun x : Ω g => |x.2 k|) μ) (P : g.image →ᵇ ℝ) :
    let A := fun x : Ω g => x.2 k * (P x.1.1 - ∫ b, P b ∂ν)
    Integrable A μ ∧ (∫ x, A x ∂μ) = 0 ∧
      ((∃ b : g.image, P b ≠ ∫ c, P c ∂ν) → ¬ BddAbove (range A)) := by
  let m := ∫ b, P b ∂ν
  let Q := P - BoundedContinuousFunction.const g.image m
  let A (x : Ω g) := x.2 k * Q x.1.1
  have hA : Integrable A μ := by
    have hCont : Continuous A :=
      ((continuous_apply k).comp continuous_snd).mul (Q.continuous.comp continuous_fst.fst)
    refine (hRadial.const_mul ‖Q‖).mono' hCont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    dsimp [A]
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (Q.norm_coe_le_norm x.1.1) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hQzero : (∫ b, Q b ∂ν) = 0 := by
    simp only [Q, sub_apply, BoundedContinuousFunction.const_apply]
    rw [integral_sub (BoundedContinuousFunction.integrable ν P) (integrable_const _), integral_const, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_smul]
    exact sub_self m
  have hCent (x : Ω g) : (∫ b, A (radialHiggsLiftRotation b x) ∂ν) = 0 := by
    change (∫ b, x.2 k * Q (b * x.1.1) ∂ν) = 0
    rw [integral_const_mul, integral_mul_right_eq_self _ x.1.1, hQzero, mul_zero]
  have hExp : (∫ x, A x ∂μ) = 0 := by
    rw [radial_lift_integral_eq_average ν μ hInv A hA]
    simp only [hCent, integral_zero]
  refine ⟨hA, hExp, ?_⟩
  rintro ⟨b, hb⟩ ⟨M, hM⟩
  have hbQ : Q b ≠ 0 := sub_ne_zero.mpr hb
  let x : Ω g := ((b, (fun _ => 1, fun _ => 1)), fun _ => (M + 1) / Q b)
  have hValue : A x = M + 1 := div_mul_cancel₀ _ hbQ
  have hle : A x ≤ M := hM (mem_range_self x)
  linarith

/-- For the exact finite Gibbs pushforwards, every ordered zero-source accumulation law
has marked-site symmetry and obeys the Haar identity for integrable probes. The product
of a radial coordinate and a Haar-centred angular probe is an integrable example. -/
theorem radial_higgs_periodic_limit_invariant_integrable {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (L : ℕ → ℕ+) (v : ∀ n, Site (L n)) (β κ lam h : ℕ → ℝ)
    (hVolume : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (hSource : Tendsto h atTop (𝓝 0)) (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U) :
    ∃ (laws : ℕ → ℕ → ProbabilityMeasure (RadialHiggsLiftSpace g)) (C : ℝ≥0),
      (∀ j n, (laws j n : Measure (RadialHiggsLiftSpace g)) =
        (radialHiggsGibbs ν τ (β n) (h j) (κ n) (lam n)).map (radialHiggsLift (v n))) ∧
      let Acc := fun j (ω : ProbabilityMeasure (RadialHiggsLiftSpace g)) =>
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => (L (φ n) : ℕ)) atTop atTop ∧
          Tendsto (laws j ∘ φ) atTop (𝓝 ω)
      (∀ j, ∃ ω, Acc j ω) ∧
      ∀ (ω : ℕ → ProbabilityMeasure (RadialHiggsLiftSpace g)), (∀ j, Acc j (ω j)) →
        (∃ (ω₀ : ProbabilityMeasure (RadialHiggsLiftSpace g)) (ψ : ℕ → ℕ),
          StrictMono ψ ∧ Tendsto (ω ∘ ψ) atTop (𝓝 ω₀)) ∧
        ∀ (ω₀ : ProbabilityMeasure (RadialHiggsLiftSpace g)) (ψ : ℕ → ℕ), StrictMono ψ →
          Tendsto (ω ∘ ψ) atTop (𝓝 ω₀) →
          let μ : Measure (RadialHiggsLiftSpace g) := ω₀
          (∀ b : g.image, MeasurePreserving (radialHiggsLiftRotation b) μ μ) ∧
          (∀ k : ℕ, (∫⁻ x, ENNReal.ofReal |x.2 k| ∂μ) ≤ C) ∧
          (∀ A : RadialHiggsLiftSpace g → ℝ, Integrable A μ →
            (∫ x, A x ∂μ) = (∫ x, (∫ b, A (radialHiggsLiftRotation b x) ∂ν) ∂μ) ∧
              ((∀ᵐ x ∂μ, (∫ b, A (radialHiggsLiftRotation b x) ∂ν) = 0) →
                (∫ x, A x ∂μ) = 0)) ∧
          ∀ (k : ℕ) (P : g.image →ᵇ ℝ),
            let A := fun x : RadialHiggsLiftSpace g => x.2 k *
              (P x.1.1 - ∫ b, P b ∂ν)
            Integrable A μ ∧ (∫ x, A x ∂μ) = 0 ∧
              ((∃ b : g.image, P b ≠ ∫ c, P c ∂ν) → ¬ BddAbove (range A)) := by
  obtain ⟨laws, hLaws, hFixed, hOrdered⟩ :=
    radial_higgs_periodic_source_removal_unbounded ν τ L v β κ lam h hVolume hSource B K U a ha hBeta hKappa hLam
  obtain ⟨H₀, hH₀⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto h hSource)
  let H := Real.toNNReal H₀
  have hH (j : ℕ) : |h j| ≤ H :=
    (hH₀ (h j) ⟨j, rfl⟩).trans (le_max_left _ _)
  obtain ⟨C, hC⟩ := radial_higgs_uniform_first_moment ν τ B H K U a ha
  have hMoment (j n k : ℕ) :
      (∫⁻ x : Ω g, ENNReal.ofReal |x.2 k| ∂(laws j n : Measure (Ω g))) ≤ C := by
    rw [hLaws j n]
    exact (hC (L n) (β n) (h j) (κ n) (lam n) (hBeta n) (hH j) (hKappa n)
      (hLam n).1 (hLam n).2).2 (v n) k
  refine ⟨laws, C, hLaws, hFixed, fun ω hAcc => ?_⟩
  obtain ⟨_, hExists, hCentered⟩ := hOrdered ω hAcc
  have hFirst (j k : ℕ) :
      (∫⁻ x : Ω g, ENNReal.ofReal |x.2 k| ∂(ω j : Measure (Ω g))) ≤ C := by
    obtain ⟨φ, _, _, hLim⟩ := hAcc j
    exact weak_radial_moment_le (laws j ∘ φ) (ω j) hLim k C (fun n => hMoment j (φ n) k)
  refine ⟨hExists, fun ω₀ ψ hψ hLim => ?_⟩
  let μ : Measure (Ω g) := ω₀
  have hMoment₀ (k : ℕ) : (∫⁻ x : Ω g, ENNReal.ofReal |x.2 k| ∂μ) ≤ C :=
    weak_radial_moment_le (ω ∘ ψ) ω₀ hLim k C (fun n => hFirst (ψ n) k)
  have hInv : ∀ b : g.image, MeasurePreserving (radialHiggsLiftRotation b) μ μ :=
    radial_higgs_lift_invariant_of_centered ν ω₀ (hCentered ω₀ ψ hψ hLim)
  refine ⟨hInv, hMoment₀, ?_, ?_⟩
  · intro A hA
    have hEq := radial_lift_integral_eq_average ν μ hInv A hA
    refine ⟨hEq, fun hCenter => hEq.trans ?_⟩
    rw [integral_congr_ae hCenter, integral_zero]
  · intro k P
    refine centered_radial_angular ν μ hInv k ?_ P
    have hMeas : Continuous (fun x : Ω g => |x.2 k|) :=
      ((continuous_apply k).comp continuous_snd).abs
    refine ⟨hMeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs, abs_abs] using (hMoment₀ k).trans_lt ENNReal.coe_lt_top

end Coelestis.QuantumFieldTheory
