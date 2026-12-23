import Coelestis.SolidState.OrthorhombicCentering

/-! SS-11 · Conventional face and body centers. -/

set_option autoImplicit false

namespace Coelestis.SolidState

example : orthoCycle (0,1,1) = (1,1,0) := rfl
example : orthoCycle (orthoCycle (1,0,1)) = (1,1,0) := rfl
example : orthoSite (1,1,1) = (1/2,1/2,1/2) := rfl
example : (1,1,0) ∈ orthoF ∧ (1,1,1) ∉ orthoF := by
  simp [orthoF, show (0 : OrthoParity) = (0,0,0) from rfl]

example : ∀ u ∈ orthoP, ∀ v ∈ orthoP, u + v ∈ orthoP := by simp [orthoP]

/-- The body-centred parity set is closed under addition: `(1,1,1) + (1,1,1) = 0`. -/
private lemma orthoI_closed : ∀ u ∈ orthoI, ∀ v ∈ orthoI, u + v ∈ orthoI := by
  intro u hu v hv
  simp only [orthoI, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv ⊢
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide

private lemma orthoI_no_axis :
    (1,0,0) ∉ orthoI ∧ (0,1,0) ∉ orthoI ∧ (0,0,1) ∉ orthoI := by
  simp only [orthoI, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- Witness: the body-centred set satisfies every hypothesis of the classification. -/
example : orthoI = orthoP ∨ orthoI = orthoI ∨ orthoI = orthoF ∨ orthoI = orthoC ∨
    orthoCycle '' orthoI = orthoC ∨ orthoCycle '' (orthoCycle '' orthoI) = orthoC :=
  orthorhombic_centering orthoI (by simp [orthoI]) orthoI_closed
    orthoI_no_axis.1 orthoI_no_axis.2.1 orthoI_no_axis.2.2

/-- Known answer: body centring is not one of the other five types (it is not `P` or `F`). -/
example : orthoI ≠ orthoP ∧ orthoI ≠ orthoF := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : ((1,1,1) : OrthoParity) ∈ orthoP := h ▸ (by simp [orthoI])
    simp only [orthoP, Set.mem_singleton_iff] at this
    exact absurd this (by decide)
  · have : ((1,1,1) : OrthoParity) ∈ orthoF := h ▸ (by simp [orthoI])
    simp only [orthoF, Set.mem_insert_iff, Set.mem_singleton_iff] at this
    revert this
    decide

end Coelestis.SolidState
