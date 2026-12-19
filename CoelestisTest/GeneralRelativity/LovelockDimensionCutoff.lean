import Coelestis.GeneralRelativity.LovelockDimensionCutoff
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open scoped BigOperators

/-- The dimension-cutoff hypotheses hold for the quadratic term in four dimensions,
for arbitrary curvature and every free component. -/
example (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a b : Fin 4) :
    lovelockTensorComponent 2 R a b = 0 :=
  lovelockTensorComponent_eq_zero_of_lt (by decide) R a b

/-- The same definition retains the nonzero order-zero diagonal component. -/
example (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    lovelockTensorComponent 0 R 0 0 = -(1 / 2) := by
  norm_num [lovelockTensorComponent]
  change (∑ x : Fin 0 → Fin 4, ∑ y : Fin 0 → Fin 4,
    (Matrix.of (fun i j : Fin 1 =>
      if Fin.cons (α := fun _ => Fin 4) 0 x i = Fin.cons (α := fun _ => Fin 4) 0 y j
      then (1 : ℝ) else 0)).det) = 1
  simp [Finset.sum_const]

/-- Its off-diagonal order-zero component vanishes. -/
example (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    lovelockTensorComponent 0 R 0 1 = 0 := by
  norm_num [lovelockTensorComponent]
  change (∑ x : Fin 0 → Fin 4, ∑ y : Fin 0 → Fin 4,
    (Matrix.of (fun i j : Fin 1 =>
      if Fin.cons (α := fun _ => Fin 4) 0 x i = Fin.cons (α := fun _ => Fin 4) 1 y j
      then (1 : ℝ) else 0)).det) = 0
  simp

end Coelestis.GeneralRelativity
