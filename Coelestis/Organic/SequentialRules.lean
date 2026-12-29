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
Catalogue id: OR-07 (extension). Proof by GPT-6.2 Sol medium.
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
    have hLater : ∀ r' ∈ rs, ∀ a b, r' a b ∨ r' b a :=
      fun r' hr' => hTotal r' (List.mem_cons_of_mem r hr')
    have hFirst := hTotal r (by simp) a b
    change (r a b ∧ (r b a → seqRule rs a b)) ∨ (r b a ∧ (r a b → seqRule rs b a))
    rcases hFirst with hab | hba
    · by_cases hba : r b a
      · rcases ih hLater with hab' | hba'
        · exact Or.inl ⟨hab, fun _ => hab'⟩
        · exact Or.inr ⟨hba, fun _ => hba'⟩
      · exact Or.inl ⟨hab, fun h => (hba h).elim⟩
    · by_cases hab : r a b
      · rcases ih hLater with hab' | hba'
        · exact Or.inl ⟨hab, fun _ => hab'⟩
        · exact Or.inr ⟨hba, fun _ => hba'⟩
      · exact Or.inr ⟨hba, fun h => (hab h).elim⟩

/-- The sequential combination of transitive rules is transitive. -/
theorem seqRule_trans {α : Type*} (rules : List (α → α → Prop))
    (hTrans : ∀ r ∈ rules, ∀ a b c, r a b → r b c → r a c) {a b c : α}
    (hab : seqRule rules a b) (hbc : seqRule rules b c) : seqRule rules a c := by
  induction rules with
  | nil => trivial
  | cons r rs ih =>
    change r a b ∧ (r b a → seqRule rs a b) at hab
    change r b c ∧ (r c b → seqRule rs b c) at hbc
    change r a c ∧ (r c a → seqRule rs a c)
    have hHead := hTrans r (by simp)
    refine ⟨hHead a b c hab.1 hbc.1, ?_⟩
    intro hca
    exact ih (fun r' hr' => hTrans r' (List.mem_cons_of_mem r hr'))
      (hab.2 (hHead b c a hbc.1 hca)) (hbc.2 (hHead c a b hca hab.1))

/-- A tie survives the whole procedure exactly when every rule ties the two ligands. -/
theorem seqRule_tie_iff {α : Type*} (rules : List (α → α → Prop)) (a b : α) :
    (seqRule rules a b ∧ seqRule rules b a) ↔ ∀ r ∈ rules, r a b ∧ r b a := by
  induction rules with
  | nil => simp [seqRule]
  | cons r rs ih =>
    change ((r a b ∧ (r b a → seqRule rs a b)) ∧
        (r b a ∧ (r a b → seqRule rs b a))) ↔ _
    constructor
    · rintro ⟨⟨hab, hLaterAB⟩, ⟨hba, hLaterBA⟩⟩ r' hr'
      rcases List.mem_cons.mp hr' with h | h
      · subst r'; exact ⟨hab, hba⟩
      · exact ih.mp ⟨hLaterAB hba, hLaterBA hab⟩ r' h
    · intro h
      obtain ⟨hab, hba⟩ := h r (by simp)
      have hLater := ih.mpr fun r' hr' => h r' (List.mem_cons_of_mem r hr')
      exact ⟨⟨hab, fun _ => hLater.1⟩, ⟨hba, fun _ => hLater.2⟩⟩

/-- Ligands exchanged by a symmetry of every (total) rule remain tied. -/
theorem seqRule_tie_of_swap {α : Type*} (rules : List (α → α → Prop))
    (hTotal : ∀ r ∈ rules, ∀ a b, r a b ∨ r b a) (σ : α → α)
    (hSymm : ∀ r ∈ rules, ∀ a b, r a b → r (σ a) (σ b)) {a b : α}
    (hab : σ a = b) (hba : σ b = a) : seqRule rules a b ∧ seqRule rules b a := by
  apply (seqRule_tie_iff rules a b).mpr
  intro r hr
  rcases hTotal r hr a b with h | h
  · exact ⟨h, by simpa [hab, hba] using hSymm r hr a b h⟩
  · exact ⟨by simpa [hab, hba] using hSymm r hr b a h, h⟩

/-- A cyclic pairwise rule on three ligands: each ligand beats itself (tie) and its successor. -/
def cyclicRule (a b : Fin 3) : Prop := a = b ∨ b = a + 1

/-- The cyclic rule is total, yet no real-valued rank represents it, alone or as the only rule of
a sequential procedure. -/
theorem cyclic_rule_has_no_rank :
    (∀ a b, cyclicRule a b ∨ cyclicRule b a) ∧
      ¬ ∃ rank : Fin 3 → ℝ, ∀ a b, seqRule [cyclicRule] a b ↔ rank b ≤ rank a := by
  constructor
  · intro a b
    fin_cases a <;> fin_cases b <;> simp only [cyclicRule] <;> decide
  rintro ⟨rank, hRank⟩
  have h01 : rank 1 ≤ rank 0 := (hRank 0 1).mp (by simp [seqRule, cyclicRule] <;> decide)
  have h12 : rank 2 ≤ rank 1 := (hRank 1 2).mp (by simp [seqRule, cyclicRule] <;> decide)
  have h20 : rank 0 ≤ rank 2 := (hRank 2 0).mp (by simp [seqRule, cyclicRule] <;> decide)
  have hReverse : seqRule [cyclicRule] 1 0 := (hRank 1 0).mpr (h20.trans h12)
  simp [seqRule, cyclicRule] at hReverse <;> omega

end Coelestis.Organic
