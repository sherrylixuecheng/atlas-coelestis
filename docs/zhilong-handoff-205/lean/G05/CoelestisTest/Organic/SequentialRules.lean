import Coelestis.Organic.SequentialRules

/-! Tests for OR-07: non-vacuity witnesses and known values.
Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.Organic

/-- Two total rules on `ℕ × ℕ`: first component first, then the second. -/
def lexRules : List (ℕ × ℕ → ℕ × ℕ → Prop) := [fun a b => b.1 ≤ a.1, fun a b => b.2 ≤ a.2]

/-- The second rule decides only the ties of the first. -/
example : seqRule lexRules (1, 2) (1, 0) ∧ ¬ seqRule lexRules (1, 0) (1, 2) ∧
    seqRule lexRules (2, 0) (1, 5) := by
  simp [lexRules, seqRule]

/-- With no rule every pair is tied. -/
example : seqRule ([] : List (ℕ → ℕ → Prop)) 0 1 ∧ seqRule ([] : List (ℕ → ℕ → Prop)) 1 0 :=
  ⟨trivial, trivial⟩

/-- Exchanging the two ligands with equal data is a symmetry: they stay tied. -/
example : seqRule [fun _ _ : Bool => True] false true ∧
    seqRule [fun _ _ : Bool => True] true false := by
  refine seqRule_tie_of_swap _ ?_ not ?_ rfl rfl
  · intro r hr a b
    rw [List.mem_singleton.mp hr]
    exact Or.inl trivial
  · intro r hr a b _
    rw [List.mem_singleton.mp hr]
    exact trivial

end Coelestis.Organic
