import Coelestis.QuantumInformation.FiniteRankRowAdd

/-! # QI-125 · Row addition on the standard basis of `ℚ²`

Witness (W): the standard basis `e₀ = (1, 0)`, `e₁ = (0, 1)` of `ℚ × ℚ` (linearly independent),
the distinct rows `i = 0`, `j = 1` and coefficient `c = 3`; both `rowAdd_involutive` and
`rowAdd_linearIndependent` are applied.

Known answers (K): the row-add replaces `e₁` by `e₁ + 3 e₀ = (3, 1)` and leaves `e₀`; undoing
with `-3` restores `(0, 1)`; and the resulting family `(1, 0), (3, 1)` is independent.
-/

set_option autoImplicit false
namespace Coelestis.QuantumInformation

private def stdRows : Fin 2 → ℚ × ℚ := ![(1, 0), (0, 1)]

private theorem stdRows_li : LinearIndependent ℚ stdRows := by
  rw [stdRows, LinearIndependent.pair_iff]
  intro s t hst
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add,
    Prod.mk_eq_zero] at hst
  exact hst

-- Known answer: the new row is `(3, 1)` and row `0` is unchanged.
example : rowAdd 0 1 (3 : ℚ) stdRows = ![(1, 0), (3, 1)] := by
  funext k
  fin_cases k <;> simp [rowAdd, stdRows]

-- Witness and known answer: the inverse row-add restores `e₁ = (0, 1)`.
example : rowAdd 0 1 (-3 : ℚ) (rowAdd 0 1 (3 : ℚ) stdRows) 1 = (0, 1) := by
  rw [rowAdd_involutive (by decide) (3 : ℚ) stdRows]
  rfl

-- Witness: the row-added family `(1, 0), (3, 1)` stays linearly independent.
example : LinearIndependent ℚ (![(1, 0), (3, 1)] : Fin 2 → ℚ × ℚ) := by
  have h := rowAdd_linearIndependent (i := (0 : Fin 2)) (j := 1) (by decide) (3 : ℚ) stdRows_li
  convert h using 1
  funext k
  fin_cases k <;> simp [rowAdd, stdRows]

end Coelestis.QuantumInformation
