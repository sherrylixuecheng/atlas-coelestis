import Mathlib.Data.Sym.NatCard
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# The 21 elasticity coefficients from tensor index symmetries (EA-33)

Minor symmetries allow each pair of indices to be unordered. Major
symmetry allows the two pairs themselves to be unordered. Functions
on this quotient encode the tensor bijectively, so there are 21
independent real coefficient slots in dimension three.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open Sym2

/-- The index obtained by forgetting order within each pair and between the two pairs. -/
def elasticComponentIndex (i j k l : Fin 3) : Sym2 (Sym2 (Fin 3)) :=
  s(s(i, j), s(k, l))

/-- Minor and major elasticity symmetries are precisely unique descent to unordered pair indices. -/
theorem elastic_tensor_symmetries_iff_unique_coefficients
    (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∀ i j k l, C i j k l = C j i k l ∧ C i j k l = C i j l k ∧
      C i j k l = C k l i j) ↔
      ∃! a : Sym2 (Sym2 (Fin 3)) → ℝ,
        ∀ i j k l, C i j k l = a (elasticComponentIndex i j k l) := by
  sorry

/-- A three-dimensional tensor with minor and major symmetries has 21 independent slots. -/
theorem elastic_tensor_component_count : Nat.card (Sym2 (Sym2 (Fin 3))) = 21 := by
  sorry

end Coelestis.Elasticity
