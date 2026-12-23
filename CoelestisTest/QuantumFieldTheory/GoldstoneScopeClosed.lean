import Coelestis.QuantumFieldTheory.GoldstoneScopeClosed

set_option autoImplicit false
open Complex MeasureTheory Set
open Filter Topology
open scoped NNReal

namespace Coelestis.QuantumFieldTheory

private def unitEnergy : ℕ → Unit → ℝ := fun _ _ => 1
private def unitCharge : ℕ → Unit → ℂ := fun _ _ => 1
private def unitOrder : ℕ → Unit → ℂ := fun _ _ => 1

/- The two conjuncts retain independent known-answer checks for the atom and
the finite-state soft conclusion. -/
example :
    (0 < (Measure.dirac (0 : ℝ≥0)) {0} ∧ (3 : ℂ) ≠ 0) ∧
      (∀ᶠ n in atTop, ∃ i : Unit, 0 < unitEnergy n i ∧
        unitEnergy n i < 2 ∧ unitCharge n i * unitOrder n i ≠ 0) := by
  refine ⟨?_, ?_⟩
  · simp
  · filter_upwards [] with n
    exact ⟨(), by norm_num [unitEnergy], by norm_num [unitEnergy], by norm_num [unitCharge, unitOrder]⟩

example : ∀ n, (∑ i : Unit, ‖unitOrder n i‖ ^ 2) ≤ (1 : ℝ) := by
  intro n
  simp [unitOrder]

/-- The headline at non-trivial data. Spectral part: `μ = δ₀ + δ₂` with the weight
`w = 3·1_{0}`, so `s·w s ≡ 0` (Ward identity) and `∫ w = 3 ≠ 0`; the conclusion
isolates the atom at zero and `w 0 = 3`. Soft part: two excitations with energies
`1/(n+1)` and `1`, charges `(1, 0)`, order amplitudes `(1, 1)`; the pairing is `1`,
the order weight `2`, and `∑ E‖q‖² = 1/(n+1) → 0`, so below `δ = 1/2` an excitation
with nonzero joint weight eventually exists. -/
example :
    (0 < (Measure.dirac (0 : ℝ≥0) + Measure.dirac 2 : Measure ℝ≥0) {0} ∧
        (if (0 : ℝ≥0) = 0 then (3 : ℂ) else 0) ≠ 0) ∧
      (∀ᶠ n : ℕ in atTop, ∃ i : Fin 2,
        0 < (![1 / ((n : ℝ) + 1), 1] : Fin 2 → ℝ) i ∧
          (![1 / ((n : ℝ) + 1), 1] : Fin 2 → ℝ) i < 1 / 2 ∧
          (![1, 0] : Fin 2 → ℂ) i * (![1, 1] : Fin 2 → ℂ) i ≠ 0) := by
  have hzero : ∀ s : ℝ≥0, ((s : ℝ) : ℂ) * (if s = 0 then (3 : ℂ) else 0) = 0 := by
    intro s
    by_cases hs : s = 0 <;> simp [hs]
  refine goldstone_scope_closed (Measure.dirac (0 : ℝ≥0) + Measure.dirac 2)
    (fun s => if s = 0 then (3 : ℂ) else 0) ?_ ?_ ?_
    (ι := fun _ => Fin 2) (fun n => ![1 / ((n : ℝ) + 1), 1]) (fun _ => ![1, 0])
    (fun _ => ![1, 1]) (b := 1) (M := 2) one_pos ?_ ?_ ?_ ?_ (by norm_num : (0 : ℝ) < 1 / 2)
  · simp only [hzero]
    exact integrable_zero _ _ _
  · intro A _
    simp only [hzero]
    exact integral_zero _ _
  · have hint : ∀ ν : Measure ℝ≥0, IsFiniteMeasure ν →
        Integrable (fun s : ℝ≥0 => if s = 0 then (3 : ℂ) else 0) ν := by
      intro ν _
      refine (integrable_const (3 : ℝ)).mono'
        (Measurable.ite (measurableSet_singleton 0) measurable_const
          measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
      by_cases hs : s = 0 <;> simp [hs]
    rw [integral_add_measure (hint _ inferInstance) (hint _ inferInstance)]
    simp [integral_dirac]
  · intro n i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      positivity
    · simp
  · filter_upwards [] with n
    simp
  · filter_upwards [] with n
    simp [Fin.sum_univ_two]
    norm_num
  · simpa [Fin.sum_univ_two, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

end Coelestis.QuantumFieldTheory
