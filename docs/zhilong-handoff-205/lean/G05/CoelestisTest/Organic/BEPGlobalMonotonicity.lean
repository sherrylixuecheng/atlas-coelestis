import Coelestis.Organic.BEPGlobalMonotonicity

/-! Tests for OR-05: non-vacuity witnesses and known values.
Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.Organic

open ChemPaperLib.Electrochemistry.Marcus

/-- For `λ = 1` the barrier is strictly increasing on `[-1, ∞)` but not on `[-2, ∞)`. -/
example : StrictMonoOn (marcusBarrier 1) (Set.Ici (-1)) ∧
    ¬ StrictMonoOn (marcusBarrier 1) (Set.Ici (-2)) := by
  constructor
  · exact (marcusBarrier_strictMonoOn_iff one_pos).mpr le_rfl
  · intro h
    have := (marcusBarrier_strictMonoOn_iff one_pos).mp h
    norm_num at this

/-- One-point path: `R = 1`, `P = 0`, shifts `0` and `2` give barriers `0` and `1`. -/
example : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 0 + (2 - 0) := by
  refine envelope_barrier_bounds (X := Unit) (S := Set.univ) (R := fun _ => 1) (P := fun _ => 0)
    (d₁ := 0) (d₂ := 2) (by norm_num) ?_ ?_
  · have h : ((fun _ : Unit => min (1 : ℝ) (0 + 0)) '' Set.univ) = {0} := by
      ext y
      simp [eq_comm]
    rw [h]
    exact isLUB_singleton
  · have h : ((fun _ : Unit => min (1 : ℝ) (0 + 2)) '' Set.univ) = {1} := by
      have hMin : min (1 : ℝ) (0 + 2) = 1 := min_eq_left (by norm_num)
      ext y
      simp [hMin, eq_comm]
    rw [h]
    exact isLUB_singleton

end Coelestis.Organic
