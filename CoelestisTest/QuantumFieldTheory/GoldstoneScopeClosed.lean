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
    exact ⟨(), by norm_num, by norm_num, by norm_num⟩

example : ∀ n, (∑ i : Unit, ‖unitOrder n i‖ ^ 2) ≤ (1 : ℝ) := by
  intro n
  simp

end Coelestis.QuantumFieldTheory
