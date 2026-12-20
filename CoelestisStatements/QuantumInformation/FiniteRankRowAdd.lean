import Mathlib

set_option autoImplicit false

/-!
# QI-125 · Elementary row addition preserves finite-rank independence

For a finite indexed family `rows : Fin m → V` over a field `𝕜`, an elementary
row-add replaces the target row `j` by `rows j + c • rows i`, with `i ≠ j`.
The operation is invertible, its inverse being the same row-add with coefficient
`-c`, and therefore preserves `LinearIndependent 𝕜`.

This is the finite-dimensional row-operation API used by rank arguments.  It
does not formalize Gaussian elimination or a matrix rank theorem.  The source
is the standard elementary-matrix treatment of row operations, e.g. Axler,
*Linear Algebra Done Right*, 3rd ed., §3.B (elementary operators).
The corresponding binary tableau route is Gottesman (1998),
https://arxiv.org/abs/quant-ph/9807006.

Catalogue: QI-125.
-/

namespace Coelestis.QuantumInformation

def rowAdd {𝕜 V : Type*} [Ring 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {m : ℕ} (i j : Fin m) (c : 𝕜) (rows : Fin m → V) : Fin m → V :=
  fun k => if k = j then rows k + c • rows i else rows k

theorem rowAdd_involutive {𝕜 V : Type*} [Ring 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : 𝕜) (rows : Fin m → V) :
    rowAdd i j (-c) (rowAdd i j c rows) = rows := by
  sorry

theorem rowAdd_linearIndependent {𝕜 V : Type*} [DivisionRing 𝕜] [AddCommGroup V]
    [Module 𝕜 V] {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : 𝕜)
    {rows : Fin m → V} (hrows : LinearIndependent 𝕜 rows) :
    LinearIndependent 𝕜 (rowAdd i j c rows) := by
  sorry

end Coelestis.QuantumInformation
