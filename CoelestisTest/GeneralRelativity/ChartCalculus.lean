import Coelestis.GeneralRelativity.ChartCalculus

/-! Tests for `Coelestis.GeneralRelativity.ChartCalculus` (helper for GR-19, GR-24, GR-65). -/

set_option autoImplicit false

open Lightlike Coelestis.GeneralRelativity

/-- Witness: the coordinate expansion applies to the first coordinate function on `ℝ²`. -/
example (x v : Fin 2 → ℝ) :
    fderiv ℝ (fun y : Fin 2 → ℝ => y 0) x v =
      ∑ m, v m * pd m (fun y : Fin 2 → ℝ => y 0) x :=
  fderiv_apply_eq_sum_pd _ x v

/-- Known answer: summing `(a, b, c) ↦ a` over `Fin 2` in rotated order gives `4`. -/
example : ∑ b : Fin 2, ∑ c : Fin 2, ∑ a : Fin 2, ((a : ℕ) : ℝ) = 4 := by
  refine (sum3_rot (n := 2) fun a _ _ => ((a : ℕ) : ℝ)).symm.trans ?_
  norm_num [Fin.sum_univ_two]
