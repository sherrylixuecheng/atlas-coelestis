import Coelestis.SolidState.PointGroupRotation

/-! SS-12 · Rotation reduction on the listed groups and on the two central examples. -/

set_option autoImplicit false
namespace Coelestis.SolidState
local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℝ

example (k : Fin 32) : CpgPreservesLattice (cpgRotations (cpgRealSet k)) :=
  (cpg_rotation_reduction _ (cpgRealSet_finite k) (cpgRealSet_one k)
    (cpgRealSet_mul k) (cpgRealSet_orthogonal k) (cpgRealSet_preservesLattice k)).2.2.2.2

/-- The identity group has no second lift over the identity rotation. -/
example : ¬ ((1 : Mat₃) ∈ ({1} : Set Mat₃) ∧ (-1 : Mat₃) ∈ ({1} : Set Mat₃)) := by
  have h1 : (1 : Mat₃) ∈ ({1} : Set Mat₃) := by simp
  rw [cpg_rotation_both_iff {1} (Set.finite_singleton _) h1 (by simp)
    (by simp [Matrix.mem_orthogonalGroup_iff']) 1 ⟨Matrix.det_one, Or.inl h1⟩]
  intro h
  have he : (-1 : Mat₃) = 1 := Set.mem_singleton_iff.mp h
  have hd := congrArg Matrix.det he
  norm_num [Matrix.det_neg] at hd

/-- For the inversion group both signs project to the identity, never to inversion. -/
example : cpgRotations ({1, -1} : Set Mat₃) = {1} := by
  ext R
  constructor
  · rintro ⟨hd, h⟩
    have hn : R ≠ -1 := by
      intro he
      rw [he] at hd
      norm_num [Matrix.det_neg] at hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with (hr | hr) | (hr | hr)
    · exact Set.mem_singleton_iff.mpr hr
    · exact (hn hr).elim
    · exact (hn (neg_eq_iff_eq_neg.mp hr)).elim
    · exact Set.mem_singleton_iff.mpr (neg_inj.mp hr)
  · intro h
    obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨Matrix.det_one, Or.inl (by simp)⟩

example : (1 : Mat₃) ∈ ({1, -1} : Set Mat₃) ∧ (-1 : Mat₃) ∈ ({1, -1} : Set Mat₃) := by
  let G : Set Mat₃ := {1, -1}
  have hm : ∀ R ∈ G, ∀ S ∈ G, R * S ∈ G := by
    simp only [G, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro R (rfl | rfl) S (rfl | rfl) <;> simp
  have ho : ∀ R ∈ G, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    simp only [G, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro R (rfl | rfl) <;> simp [Matrix.mem_orthogonalGroup_iff']
  have h1 : (1 : Mat₃) ∈ G := by simp [G]
  exact (cpg_rotation_both_iff G ((Set.finite_singleton _).insert _) h1 hm ho 1
    ⟨Matrix.det_one, Or.inl h1⟩).mpr (by simp [G])

end Coelestis.SolidState
