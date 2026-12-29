import Coelestis.CriticalPhenomena.FSSInfiniteVolumeConditionedDLR

/-!
# Tests for CP-18.15 · The symmetry-broken state is a Gibbs state

* Witness: the limit from CP-18.4 of the one-point model (`d = 3`, `N = 1`, `β = 4`) satisfies the
  hypotheses of `fssIVLimit_condGibbs`; its long-range order is the one CP-18.4 provides.
* Known answer: the specification in any volume fixes constant observables, `γ_Λ c = c`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Coelestis.CriticalPhenomena.Test

private theorem cdConstant_three : fssUniConstant 3 = 31 / 32 := by
  norm_num [fssUniConstant]

/-- Witness for CP-18.15 on the limit of the one-point model. -/
example : ∃ μ : Measure (fssIVConfig 3 1), IsProbabilityMeasure μ ∧
    ∃ k : Fin 1, ∃ A : Set (fssIVConfig 3 1), MeasurableSet A ∧ 0 < μ A ∧
      ∫ ω, (ω 0 k : ℝ) ∂(ProbabilityTheory.cond μ A) ≠ 0 ∧
      ∀ (Λ : Finset (Fin 3 → ℤ)) (F : fssIVConfig 3 1 → ℝ), Measurable F →
        ∀ C : ℝ, (∀ ω, |F ω| ≤ C) →
          ∫ ω, F ω ∂(ProbabilityTheory.cond μ A) =
            ∫ ω, fssIVBoxKernel (Measure.dirac ()) (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) 4 Λ F ω
              ∂(ProbabilityTheory.cond μ A) := by
  obtain ⟨φ, hφ, μ, hμ, hconv, hLRO⟩ := fssIVTorusGibbs_infiniteVolumeLRO (d := 3) (by norm_num)
    (Measure.dirac ()) (σ := fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) measurable_const
    (fun _ => by simp) (β := 4) (by norm_num) (by rw [cdConstant_three]; norm_num)
  obtain ⟨k, A, hAm, hpos, -, -, hne, hDLR⟩ := fssIVLimit_condGibbs (by norm_num)
    (Measure.dirac ()) measurable_const (fun _ => by simp) (by norm_num) φ hφ μ hconv hLRO
  exact ⟨μ, hμ, k, A, hAm, hpos, hne, hDLR⟩

/-- Known answer: the specification in any finite volume fixes constant observables. -/
example (Λ : Finset (Fin 3 → ℤ)) (c : ℝ) (η : fssIVConfig 3 1) :
    fssIVBoxKernel (Measure.dirac ()) (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) 4 Λ
      (fun _ => c) η = c := by
  unfold fssIVBoxKernel
  rw [integral_const_mul, mul_div_cancel_right₀ _
    (fssBox_den_pos (Measure.dirac ()) measurable_const 4 Λ η).ne']

end Coelestis.CriticalPhenomena.Test
