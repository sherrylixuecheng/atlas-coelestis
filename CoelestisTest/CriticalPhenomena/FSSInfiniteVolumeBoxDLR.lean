import Coelestis.CriticalPhenomena.FSSInfiniteVolumeLimit
import Coelestis.CriticalPhenomena.FSSInfiniteVolumeBoxDLR

/-!
# Tests for CP-18.12–CP-18.14 · DLR equation in every finite volume

* Witness (CP-18.12): the torus DLR identity applies to the one-point model on the torus
  `(ZMod 4)^0`, `Λ = {0}`, `Δ = ∅` and the constant observable `1`; the `d = 3` case is
  exercised through CP-18.13 below.
* Witnesses (CP-18.13, CP-18.14): the limit from CP-18.4 of the one-point model satisfies the
  hypotheses of the finite-volume DLR equation, for a two-site volume and the constant observable
  `1`, and for the bounded measurable indicator of the event `{ω | (ω 0 0 : ℝ) ≤ 0}`.
* Known answers: the neighbourhood of the empty volume is empty; the bond energy of a constant
  configuration is `0`; the specification in the empty volume is the identity, `γ_∅ f = f`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Coelestis.CriticalPhenomena.Test

private theorem boxConstant_three : fssUniConstant 3 = 31 / 32 := by
  norm_num [fssUniConstant]

/-- Witness for CP-18.12: the hypotheses hold together for the one-point model on the torus
`(ZMod 4)^0` (the reduction is trivially injective there). -/
example :
    ∫ ω : (Fin 0 → ZMod 4) → Unit,
        (BoundedContinuousFunction.const (fssIVConfig 0 1) (1 : ℝ))
          (fssIVExtend (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) ω)
        ∂(fssUniGibbsMeasure (Measure.dirac ()) (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ))
          (fssUniTorusCoupling 4)) =
      ∫ ω : (Fin 0 → ZMod 4) → Unit,
        fssIVBoxKernel (Measure.dirac ()) (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) 4 {0}
          (BoundedContinuousFunction.const (fssIVConfig 0 1) (1 : ℝ))
          (fssIVExtend (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) ω)
        ∂(fssUniGibbsMeasure (Measure.dirac ()) (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ))
          (fssUniTorusCoupling 4)) :=
  fssIVTorusGibbs_boxDLR _ measurable_const (fun _ => by simp) (by norm_num) {0} ∅
    (fun z _ w _ _ => funext fun i => i.elim0) _ (fun _ _ _ => rfl)

/-- Witness for CP-18.13: the limit of the one-point model satisfies the DLR equation in the
two-site volume `{0, e₀}` for the constant observable `1`. -/
example : ∃ μ : Measure (fssIVConfig 3 1), IsProbabilityMeasure μ ∧
    ∫ ω, (BoundedContinuousFunction.const (fssIVConfig 3 1) (1 : ℝ)) ω ∂μ =
      ∫ ω, fssIVBoxKernel (Measure.dirac ()) (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) 4
        {0, Pi.single 0 1} (BoundedContinuousFunction.const (fssIVConfig 3 1) (1 : ℝ)) ω ∂μ := by
  obtain ⟨φ, hφ, μ, hμ, hconv, -⟩ := fssIVTorusGibbs_infiniteVolumeLRO (d := 3) (by norm_num)
    (Measure.dirac ()) (σ := fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) measurable_const
    (fun _ => by simp) (β := 4) (by norm_num) (by rw [boxConstant_three]; norm_num)
  exact ⟨μ, hμ, fssIVLimit_boxDLR _ measurable_const (fun _ => by simp) (by norm_num) φ hφ μ
    hconv _ ∅ _ (fun _ _ _ => rfl)⟩

/-- Witness for CP-18.14: the limit of the one-point model satisfies the DLR equation in the
volume `{0}` for the indicator of `{ω | ω₀ ≤ 0}`, a bounded measurable, discontinuous observable. -/
example : ∃ μ : Measure (fssIVConfig 3 1), IsProbabilityMeasure μ ∧
    ∫ ω, Set.indicator {ω : fssIVConfig 3 1 | (ω 0 0 : ℝ) ≤ 0} (fun _ => (1 : ℝ)) ω ∂μ =
      ∫ ω, fssIVBoxKernel (Measure.dirac ()) (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) 4 {0}
        (Set.indicator {ω : fssIVConfig 3 1 | (ω 0 0 : ℝ) ≤ 0} fun _ => (1 : ℝ)) ω ∂μ := by
  obtain ⟨φ, hφ, μ, hμ, hconv, -⟩ := fssIVTorusGibbs_infiniteVolumeLRO (d := 3) (by norm_num)
    (Measure.dirac ()) (σ := fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) measurable_const
    (fun _ => by simp) (β := 4) (by norm_num) (by rw [boxConstant_three]; norm_num)
  have hm : MeasurableSet {ω : fssIVConfig 3 1 | (ω 0 0 : ℝ) ≤ 0} :=
    measurableSet_le (measurable_subtypeVal.comp ((measurable_pi_apply 0).comp
      (measurable_pi_apply 0))) measurable_const
  refine ⟨μ, hμ, fssIVLimit_boxDLR_measurable _ measurable_const (fun _ => by simp)
    (by norm_num) φ hφ μ hconv _ (measurable_const.indicator hm) 1 fun ω => ?_⟩
  by_cases h : ω ∈ {ω : fssIVConfig 3 1 | (ω 0 0 : ℝ) ≤ 0}
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

/-- Known answer: the empty volume has an empty neighbourhood. -/
example : fssIVBoxNbhd (∅ : Finset (Fin 3 → ℤ)) = ∅ := by
  simp [fssIVBoxNbhd]

/-- Known answer: a constant configuration has zero bond energy in every volume. -/
example (β : ℝ) (Λ : Finset (Fin 3 → ℤ)) (c : Fin 2 → Set.Icc (-1 : ℝ) 1) :
    fssIVBoxEnergy β Λ (fun _ => c) = 0 := by
  simp [fssIVBoxEnergy]

/-- Known answer: the specification in the empty volume is the identity. -/
example (f : fssIVConfig 3 1 → ℝ) (η : fssIVConfig 3 1) :
    fssIVBoxKernel (Measure.dirac ()) (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) 4 ∅ f η = f η := by
  have hE : fssIVBoxEnergy 4 (∅ : Finset (Fin 3 → ℤ)) η = 0 := by
    simp [fssIVBoxEnergy, fssIVBoxNbhd]
  have hP : (fssIVBoxPrior (Measure.dirac ()) (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ))
      (∅ : Finset (Fin 3 → ℤ))).real Set.univ = 1 := by
    simp [fssIVBoxPrior, Measure.real]
  unfold fssIVBoxKernel
  simp only [Function.updateFinset_empty, hE, neg_zero, Real.exp_zero, mul_one, integral_const,
    hP, smul_eq_mul, one_mul, div_one]

end Coelestis.CriticalPhenomena.Test
