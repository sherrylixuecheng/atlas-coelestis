import A4Proof.Core

/-!
# Sector partition and sufficiency theorem

The six sectors cover all couplings satisfying the criterion. `main_conjecture_from_sectors` combines their nonnegativity statements.
-/

namespace A4Proof

/-- Sufficiency on a sector defined by `P : Couplings → Prop`. -/
def SectorGoal (P : Couplings → Prop) : Prop :=
  ∀ (l : Couplings), C l → P l → ∀ (u v w : Doublet), 0 ≤ potential l u v w

/-- S0: zero-offset plane `Λ₀ = 0`. -/
def S0 (l : Couplings) : Prop := l.l0 = 0

/-- S1: strictly positive-definite block `Λ₃ > 0` and `s = low l > 0`. -/
noncomputable def S1 (l : Couplings) : Prop := 0 < l.l3 ∧ 0 < low l

/-- S2: strictly negative offset `Λ₀ < 0` (reduces to `S1` via `P02`). -/
def S2 (l : Couplings) : Prop := l.l0 < 0

/-- S3: concave off-diagonal block `M ⪯ 0`, i.e., `λ_max(M) = high l ≤ 0`. -/
noncomputable def S3 (l : Couplings) : Prop := high l ≤ 0

/-- S4: trace-bound sector `Λ₀ ≥ 0` and `Λ₀ + s ≥ 0` (note `(43a)` gives `Λ₀ + Λ₃ ≥ 0`). -/
noncomputable def S4 (l : Couplings) : Prop := 0 ≤ l.l0 ∧ 0 ≤ l.l0 + low l

/-- U: core undecided indefinite sector `Λ₀ > 0`, `s < -Λ₀`, `λ_max(M) > 0`, `s < Λ₃`. -/
noncomputable def U (l : Couplings) : Prop :=
  0 < l.l0 ∧ low l < -l.l0 ∧ 0 < high l ∧ low l < l.l3

/-- Exhaustive partition of `C l` into `S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4 ∪ U` with zero gaps. -/
theorem sector_partition (l : Couplings) (h : C l) :
    S0 l ∨ S1 l ∨ S2 l ∨ S3 l ∨ S4 l ∨ U l := by
  rcases lt_trichotomy l.l0 0 with hneg | hzero | hpos
  · exact Or.inr (Or.inr (Or.inl hneg))
  · exact Or.inl hzero
  · by_cases hs : 0 ≤ l.l0 + low l
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_of_lt hpos, hs⟩))))
    · have hlow_lt : low l < -l.l0 := by linarith
      have h43a : 0 ≤ l.l0 + l.l3 := h.h43a
      have hlow_lt_l3 : low l < l.l3 := by linarith
      by_cases hhigh : high l ≤ 0
      · exact Or.inr (Or.inr (Or.inr (Or.inl hhigh)))
      · have hhigh_pos : 0 < high l := lt_of_not_ge hhigh
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpos, hlow_lt, hhigh_pos, hlow_lt_l3⟩))))

/-- Combining the six sufficiency statements proves `MainConjecture`. -/
theorem main_conjecture_from_sectors
    (hS0 : SectorGoal S0)
    (hS1 : SectorGoal S1)
    (hS2 : SectorGoal S2)
    (hS3 : SectorGoal S3)
    (hS4 : SectorGoal S4)
    (hU  : SectorGoal U) : MainConjecture := by
  intro l hC u v w
  rcases sector_partition l hC with h0 | h1 | h2 | h3 | h4 | hU'
  · exact hS0 l hC h0 u v w
  · exact hS1 l hC h1 u v w
  · exact hS2 l hC h2 u v w
  · exact hS3 l hC h3 u v w
  · exact hS4 l hC h4 u v w
  · exact hU l hC hU' u v w

#print axioms A4Proof.sector_partition
#print axioms A4Proof.main_conjecture_from_sectors

end A4Proof
