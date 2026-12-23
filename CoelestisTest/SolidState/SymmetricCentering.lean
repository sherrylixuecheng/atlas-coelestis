import Coelestis.SolidState.SymmetricCentering

/-! Tests for SS-11 (`SymmetricCentering`).

Known answers for the basal swap and the three-axis cycle (base centering C is
not cycle-closed, which is why cubic cells exclude it). Witnesses: the
body-centred set I satisfies every hypothesis of the cubic theorem, and the
base-centred set C every hypothesis of the tetragonal theorem. -/

set_option autoImplicit false
namespace Coelestis.SolidState

example : basalSwap (1,0,1) = (0,1,1) := rfl

/-- Known answer: cycling the C translation `(1,1,0)` gives `(1,0,1) ∉ C`. -/
example : orthoCycle (1, 1, 0) = (1, 0, 1) ∧ (1, 0, 1) ∉ orthoC := by
  refine ⟨rfl, ?_⟩
  simp only [orthoC, Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide

/-- Witness: body centring satisfies all cubic hypotheses. -/
example : orthoI = orthoP ∨ orthoI = orthoI ∨ orthoI = orthoF := by
  apply cubic_half_grid_centering
  · simp only [orthoI, Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide
  · intro u hu v hv
    simp only [orthoI, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv ⊢
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
  · simp only [orthoI, Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide
  · simp only [orthoI, Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide
  · simp only [orthoI, Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide
  · intro u hu
    simp only [orthoI, Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
    rcases hu with rfl | rfl <;> decide

/-- Witness: base centring satisfies all tetragonal hypotheses. -/
example : orthoC = orthoP ∨ orthoC = orthoC ∨ orthoC = orthoI ∨ orthoC = orthoF := by
  apply tetragonal_half_grid_centering
  · simp only [orthoC, Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide
  · intro u hu v hv
    simp only [orthoC, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv ⊢
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
  · simp only [orthoC, Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide
  · simp only [orthoC, Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide
  · simp only [orthoC, Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide
  · intro u hu
    simp only [orthoC, Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
    rcases hu with rfl | rfl <;> decide

end Coelestis.SolidState
