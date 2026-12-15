import A4Proof.MainGoal
import A4Proof.Proof02_NonPositiveL0
import A4Proof.Proof03_TraceBound
import A4Proof.Proof04_ConcaveReduction
import A4Proof.Proof07_NeutralSufficiency
import A4Proof.Proof05_PositiveBlock
import A4Proof.Proof06d_IndefiniteSector

/-!
# Sufficiency for three doublets

The six sector theorems imply `main_conjecture` for all real couplings and all doublets.
-/

namespace A4Proof

theorem slot_S0 : SectorGoal S0 := by
  intro l hC h0 u v w
  exact zero_offset_sufficient l hC h0 u v w

theorem slot_S4 : SectorGoal S4 := by
  intro l hC h4 u v w
  exact sector_S4_sufficient_of_C l hC h4.1 h4.2 u v w

theorem slot_S2_of_S1 (hS1 : SectorGoal S1) : SectorGoal S2 := by
  intro l hC h2 u v w
  obtain ⟨h3, hlow, _, _⟩ := sector_S2_positive_definite l hC h2
  exact hS1 l hC ⟨h3, hlow⟩ u v w

/-- Legacy 3-slot wrapper retained for CI compatibility. -/
theorem main_conjecture_of_remaining_slots
    (hS1 : SectorGoal S1)
    (hS3 : SectorGoal S3)
    (hU  : SectorGoal U) : MainConjecture :=
  main_conjecture_from_sectors slot_S0 hS1 (slot_S2_of_S1 hS1) hS3 slot_S4 hU

/-- Legacy 1-slot wrapper retained for CI compatibility. -/
theorem main_conjecture_of_U (hU : SectorGoal U) : MainConjecture :=
  main_conjecture_from_sectors slot_S0 sectorGoal_S1 sectorGoal_S2 sectorGoal_S3 slot_S4 hU

/-- **Unconditional Main Theorem (`MainConjecture`)**:
every coupling vector `l : Couplings` satisfying the Lavoura–Milagre criterion `C l`
yields a nonnegative quartic potential `0 ≤ potential l u v w` on all of `(ℂ²)³`. -/
theorem main_conjecture : MainConjecture :=
  main_conjecture_of_U sectorGoal_U

#print axioms A4Proof.slot_S0
#print axioms A4Proof.slot_S4
#print axioms A4Proof.slot_S2_of_S1
#print axioms A4Proof.main_conjecture_of_remaining_slots
#print axioms A4Proof.main_conjecture_of_U
#print axioms A4Proof.main_conjecture

end A4Proof
