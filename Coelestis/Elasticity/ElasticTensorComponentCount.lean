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
  constructor
  · intro h
    let f := Sym2.lift₂ ⟨C, fun i j k l => ⟨(h i j k l).1, (h i j k l).2.1⟩⟩
    have hf (a b : Sym2 (Fin 3)) : f a b = f b a :=
      Sym2.inductionOn₂ a b fun i j k l => (h i j k l).2.2
    let a := Sym2.lift ⟨f, hf⟩
    refine ⟨a, fun _ _ _ _ => rfl, ?_⟩
    intro other hOther
    funext w
    induction w using Sym2.inductionOn with
    | _ p q =>
      induction p, q using Sym2.inductionOn₂ with
      | _ i j k l => exact (hOther i j k l).symm
  · rintro ⟨a, ha, _⟩ i j k l
    simp only [ha, elasticComponentIndex]
    exact ⟨congrArg (fun z => a s(z, s(k, l))) Sym2.eq_swap,
      congrArg (fun z => a s(s(i, j), z)) Sym2.eq_swap, congrArg a Sym2.eq_swap⟩

/-- A three-dimensional tensor with minor and major symmetries has 21 independent slots. -/
theorem elastic_tensor_component_count : Nat.card (Sym2 (Sym2 (Fin 3))) = 21 := by
  rw [Sym2.natCard, Sym2.natCard, Nat.card_fin]
  decide

end Coelestis.Elasticity
