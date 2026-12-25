import Coelestis.RateTheory.VariationalTSTCrossings
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# RT-06 · Tests of the crossing-count TST bound

Two trajectories with region boundaries `a = 0`, `b = 1` and surface `s = 1/2`: a direct one
`-1, 2` (weight 1) that crosses once, and a recrossing one `-1, 2, -1, 2` (weight 2) that crosses
forward twice and backward once. Known answers: the crossing counts of the recrossing
trajectory, the reactive weight `3` and the TST flux `5`, so the TST bound is strict here, and the
equality criterion correctly reports the recrossing. The direct trajectory alone attains equality.
The witness shows that all hypotheses of the headline results hold together.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory.Test

open Coelestis.RateTheory

/-- Direct trajectory `-1, 2`. -/
noncomputable def direct (n : ℕ) : ℝ := if n = 0 then -1 else 2

/-- Oscillating trajectory `-1, 2, -1, 2, …`. -/
noncomputable def osc (n : ℕ) : ℝ := if n % 2 = 0 then -1 else 2

noncomputable def ensX : Fin 2 → ℕ → ℝ := ![direct, osc]
def ensT : Fin 2 → ℕ := ![1, 3]
noncomputable def ensW : Fin 2 → ℝ := ![1, 2]

theorem osc_forward : forwardCrossings osc 3 (1 / 2) = 2 := by
  have hFilter : (Finset.range 3).filter (fun i => osc i < 1 / 2 ∧ 1 / 2 ≤ osc (i + 1)) =
      {0, 2} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hLt, hLe⟩
      interval_cases i <;> norm_num [osc] at *
    · rintro (rfl | rfl) <;> norm_num [osc]
  rw [forwardCrossings, hFilter]
  rfl

theorem osc_backward : backwardCrossings osc 3 (1 / 2) = 1 := by
  have hFilter : (Finset.range 3).filter (fun i => 1 / 2 ≤ osc i ∧ osc (i + 1) < 1 / 2) =
      {1} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hLe, hLt⟩
      interval_cases i <;> norm_num [osc] at *
    · rintro rfl; norm_num [osc]
  rw [backwardCrossings, hFilter]
  rfl

theorem direct_forward : forwardCrossings direct 1 (1 / 2) = 1 := by
  have hFilter : (Finset.range 1).filter (fun i => direct i < 1 / 2 ∧ 1 / 2 ≤ direct (i + 1)) =
      {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, -, -⟩; omega
    · rintro rfl; norm_num [direct]
  rw [forwardCrossings, hFilter]
  rfl

/-- Known answer: the reactive weight is `1 + 2 = 3`. -/
theorem ens_reactiveFlux : reactiveFlux 0 1 ensW ensX ensT = 3 := by
  have hR : ∀ i, IsReactive 0 1 (ensX i) (ensT i) := by
    intro i; fin_cases i <;> norm_num [IsReactive, ensX, ensT, direct, osc]
  rw [reactiveFlux, Fin.sum_univ_two, ite_eq_left (hR 0), ite_eq_left (hR 1)]
  norm_num [ensW]

/-- Known answer: the TST flux through `s = 1/2` is `1·1 + 2·2 = 5`. -/
theorem ens_tstFlux : tstFlux ensW ensX ensT (1 / 2) = 5 := by
  simp only [tstFlux, Fin.sum_univ_two, ensW, ensX, ensT, Matrix.cons_val_zero,
    Matrix.cons_val_one, direct_forward, osc_forward]
  norm_num

/-- Non-vacuity witness: all hypotheses of the headline results hold together. -/
theorem ens_hypotheses :
    (∀ i, 0 ≤ ensW i) ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
      (∀ i, ensX i 0 < 0) ∧ (∀ i, IsReactive 0 1 (ensX i) (ensT i)) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [ensW]
  · intro i; fin_cases i <;> norm_num [ensX, direct, osc]
  · intro i; fin_cases i <;> norm_num [IsReactive, ensX, ensT, direct, osc]

/-- The bound applied to the ensemble agrees with the known answers `3 ≤ 5`. -/
example : reactiveFlux 0 1 ensW ensX ensT ≤ tstFlux ensW ensX ensT (1 / 2) :=
  reactiveFlux_le_tstFlux 0 1 (1 / 2) ensW ensX ensT ens_hypotheses.1 (by norm_num) (by norm_num)

/-- The recrossing trajectory has a backward crossing, so equality fails, as the criterion says. -/
example : reactiveFlux 0 1 ensW ensX ensT ≠ tstFlux ensW ensX ensT (1 / 2) := by
  intro hEq
  have hCrit := (reactiveFlux_eq_tstFlux_iff_of_start 0 1 (1 / 2) ensW ensX ensT
    ens_hypotheses.1 (by norm_num) (by norm_num) ens_hypotheses.2.2.2.2.1).mp hEq 1
    (by norm_num [ensW])
  have hBack : backwardCrossings (ensX 1) (ensT 1) (1 / 2) = 1 := by
    simpa [ensX, ensT] using osc_backward
  omega

/-- The direct trajectory alone attains equality, as the criterion predicts. -/
example : reactiveFlux 0 1 (fun _ : Fin 1 => (1 : ℝ)) (fun _ => direct) (fun _ => 1) =
    tstFlux (fun _ : Fin 1 => (1 : ℝ)) (fun _ => direct) (fun _ => 1) (1 / 2) := by
  rw [reactiveFlux_eq_tstFlux_iff 0 1 (1 / 2) _ _ _ (fun _ => zero_le_one) (by norm_num)
    (by norm_num)]
  intro _ _
  rw [direct_forward, ite_eq_left (by norm_num [IsReactive, direct])]

/-- The variational surface exists for the test ensemble and its flux bounds the reactive weight
`3`. -/
example : ∃ sStar ∈ Set.Icc (0 : ℝ) 1, 3 ≤ tstFlux ensW ensX ensT sStar := by
  obtain ⟨sStar, hMem, -, -, hBound⟩ :=
    exists_variational_surface 0 1 ensW ensX ensT ens_hypotheses.1 (by norm_num)
  exact ⟨sStar, hMem, ens_reactiveFlux ▸ hBound⟩

end Coelestis.RateTheory.Test
