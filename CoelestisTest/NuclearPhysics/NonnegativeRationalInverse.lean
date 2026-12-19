import Coelestis.NuclearPhysics.NonnegativeRationalInverse

open Coelestis.NuclearPhysics

open Englib.Nuclear

private def oneGroup : Delayed (Fin 1) where
  Λ := 1
  β := fun _ => 1
  decay := fun _ => 1
  Λ_pos := by norm_num
  β_nonneg := by intro i; norm_num
  decay_pos := by intro i; norm_num

example : oneGroup.inhour 1 = 3 / 2 := by
  norm_num [Delayed.inhour, oneGroup]

example : ∃! x : ℝ, 0 ≤ x ∧ oneGroup.inhour x = 3 / 2 :=
  rational_sum_existsUnique_nonnegative oneGroup (by norm_num)

example {ι : Type} [Fintype ι] (D : Delayed ι) : ∃! x : ℝ, 0 ≤ x ∧ D.inhour x = 0 :=
  rational_sum_existsUnique_nonnegative D le_rfl

example {ι : Type} [Fintype ι] (D : Delayed ι) {x : ℝ}
    (hx : 0 ≤ x) (hzero : D.inhour x = 0) : x = 0 :=
  (rational_sum_existsUnique_nonnegative D (y := 0) le_rfl).unique
    ⟨hx, hzero⟩ ⟨le_rfl, D.inhour_zero⟩
