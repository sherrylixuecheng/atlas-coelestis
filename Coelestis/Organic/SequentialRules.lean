import Mathlib.Tactic

/-!
# OR-07 · Sequential application of ranking rules

**Theory.** The CIP procedure applies sequence rules in a fixed order: a later rule is consulted
only for ligands that all earlier rules leave tied. Each rule is modelled by a relation `r a b`,
"`a` ranks no lower than `b`", on the ligands of one centre. The chemistry of a rule is an input.

**Results.** If every rule is a total preorder, so is the sequential combination
(`seqRule_total`, `seqRule_trans`), and two ligands stay tied exactly when every rule ties them
(`seqRule_tie_iff`). A symmetry of all rules that exchanges two ligands leaves them tied
(`seqRule_tie_of_swap`), so constitutionally equivalent ligands get no rank. Transitivity of each
single rule cannot be dropped: a pairwise rule that is only total can cycle on three ligands, and
then no assignment of numerical ranks represents it (`cyclic_rule_has_no_rank`).

**Proof sketch.** Induction on the list of rules. The cycle is rock–paper–scissors on `Fin 3`.

**Not covered.** The agreement of any concrete rule with the IUPAC text, hierarchical digraphs,
auxiliary descriptors.
Catalogue id: OR-07 (extension). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Organic

/-- Rules applied in order; a later rule acts only on ties of the earlier ones. -/
def seqRule {α : Type*} : List (α → α → Prop) → α → α → Prop
  | [], _, _ => True
  | r :: rs, a, b => r a b ∧ (r b a → seqRule rs a b)

/-- The sequential combination of total rules is total. -/
theorem seqRule_total {α : Type*} (rules : List (α → α → Prop))
    (hTotal : ∀ r ∈ rules, ∀ a b, r a b ∨ r b a) (a b : α) :
    seqRule rules a b ∨ seqRule rules b a := by
  induction rules with
  | nil => exact Or.inl trivial
  | cons r rs ih =>
    have hr := hTotal r List.mem_cons_self a b
    have hrs := ih fun s hs => hTotal s (List.mem_cons_of_mem r hs)
    by_cases h1 : r a b
    · by_cases h2 : r b a
      · rcases hrs with h | h
        · exact Or.inl ⟨h1, fun _ => h⟩
        · exact Or.inr ⟨h2, fun _ => h⟩
      · exact Or.inl ⟨h1, fun h => absurd h h2⟩
    · exact Or.inr ⟨hr.resolve_left h1, fun h => absurd h h1⟩

/-- The sequential combination of transitive rules is transitive. -/
theorem seqRule_trans {α : Type*} (rules : List (α → α → Prop))
    (hTrans : ∀ r ∈ rules, ∀ a b c, r a b → r b c → r a c) {a b c : α}
    (hab : seqRule rules a b) (hbc : seqRule rules b c) : seqRule rules a c := by
  induction rules with
  | nil => exact trivial
  | cons r rs ih =>
    have hr := hTrans r List.mem_cons_self
    have hrs := ih fun s hs => hTrans s (List.mem_cons_of_mem r hs)
    obtain ⟨h1, h1'⟩ := hab
    obtain ⟨h2, h2'⟩ := hbc
    exact ⟨hr a b c h1 h2, fun hca => hrs (h1' (hr b c a h2 hca)) (h2' (hr c a b hca h1))⟩

/-- A tie survives the whole procedure exactly when every rule ties the two ligands. -/
theorem seqRule_tie_iff {α : Type*} (rules : List (α → α → Prop)) (a b : α) :
    (seqRule rules a b ∧ seqRule rules b a) ↔ ∀ r ∈ rules, r a b ∧ r b a := by
  induction rules with
  | nil =>
    constructor
    · intro _ r hr
      exact absurd hr List.not_mem_nil
    · intro _
      exact ⟨trivial, trivial⟩
  | cons r rs ih =>
    constructor
    · rintro ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ s hs
      rcases List.mem_cons.mp hs with h | h
      · rw [h]
        exact ⟨h1, h2⟩
      · exact ih.mp ⟨h1' h2, h2' h1⟩ s h
    · intro h
      have hr := h r List.mem_cons_self
      have hrs := ih.mpr fun s hs => h s (List.mem_cons_of_mem r hs)
      exact ⟨⟨hr.1, fun _ => hrs.1⟩, ⟨hr.2, fun _ => hrs.2⟩⟩

/-- Ligands exchanged by a symmetry of every (total) rule remain tied. -/
theorem seqRule_tie_of_swap {α : Type*} (rules : List (α → α → Prop))
    (hTotal : ∀ r ∈ rules, ∀ a b, r a b ∨ r b a) (σ : α → α)
    (hSymm : ∀ r ∈ rules, ∀ a b, r a b → r (σ a) (σ b)) {a b : α}
    (hab : σ a = b) (hba : σ b = a) : seqRule rules a b ∧ seqRule rules b a := by
  refine (seqRule_tie_iff rules a b).mpr fun r hr => ?_
  have h1 : r a b → r b a := by
    intro h
    have h' := hSymm r hr a b h
    rwa [hab, hba] at h'
  have h2 : r b a → r a b := by
    intro h
    have h' := hSymm r hr b a h
    rwa [hab, hba] at h'
  rcases hTotal r hr a b with h | h
  · exact ⟨h, h1 h⟩
  · exact ⟨h2 h, h⟩

/-- A cyclic pairwise rule on three ligands: each ligand beats itself (tie) and its successor. -/
def cyclicRule (a b : Fin 3) : Prop := a = b ∨ b = a + 1

/-- The cyclic rule is total, yet no real-valued rank represents it, alone or as the only rule of
a sequential procedure. -/
theorem cyclic_rule_has_no_rank :
    (∀ a b, cyclicRule a b ∨ cyclicRule b a) ∧
      ¬ ∃ rank : Fin 3 → ℝ, ∀ a b, seqRule [cyclicRule] a b ↔ rank b ≤ rank a := by
  constructor
  · unfold cyclicRule
    decide
  · rintro ⟨rank, h⟩
    have h01 : seqRule [cyclicRule] 0 1 := ⟨by unfold cyclicRule; decide, fun _ => trivial⟩
    have h12 : seqRule [cyclicRule] 1 2 := ⟨by unfold cyclicRule; decide, fun _ => trivial⟩
    have h02 : ¬ seqRule [cyclicRule] 0 2 := by
      rintro ⟨h', -⟩
      revert h'
      unfold cyclicRule
      decide
    exact h02 ((h 0 2).mpr (le_trans ((h 1 2).mp h12) ((h 0 1).mp h01)))

end Coelestis.Organic
