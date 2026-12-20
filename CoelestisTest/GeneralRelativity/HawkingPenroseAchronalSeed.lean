import Coelestis.GeneralRelativity.HawkingPenroseAchronalSeed
import Mathlib.Topology.Instances.Real.Lemmas

/-! # GR-14 · A non-achronal pair in an ordered time-axis model -/

set_option autoImplicit false
open Set Coelestis.GeneralRelativity

private def seedInputs : Set ℝ := {0, 1}

example :
    let S := seedInputs \ hawkingPenroseFuture (· < ·) seedInputs
    S.Nonempty ∧ IsCompact S ∧ (∀ x ∈ S, ∀ y ∈ S, ¬x < y) ∧
      hawkingPenroseFuture (· ≤ ·) S \ hawkingPenroseFuture (· < ·) S =
        hawkingPenroseFuture (· ≤ ·) seedInputs \ hawkingPenroseFuture (· < ·) seedInputs :=
  hawking_penrose_achronal_seed (· ≤ ·) (· < ·)
    (fun _ => le_rfl) le_trans le_of_lt lt_irrefl lt_of_le_of_lt (fun _ => isClosed_Iic)
    (fun _ => isOpen_Ioi) (isCompact_singleton.insert 0) ⟨0, by simp [seedInputs]⟩

example : seedInputs \ hawkingPenroseFuture (· < ·) seedInputs = ({0} : Set ℝ) := by
  ext x
  change (x ∈ seedInputs ∧ ¬(∃ p ∈ seedInputs, p < x)) ↔ x = 0
  simp only [seedInputs, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, hn⟩
    · rfl
    · exact (hn ⟨0, Or.inl rfl, zero_lt_one⟩).elim
  · rintro rfl
    refine ⟨Or.inl rfl, ?_⟩
    rintro ⟨p, rfl | rfl, hp⟩
    · exact (lt_irrefl 0 hp)
    · exact (not_lt_of_ge zero_le_one hp)
