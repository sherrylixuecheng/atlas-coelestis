import Coelestis.SolidState.PointGroupRestriction

/-! SS-12 · Concrete trace and orbit checks. -/
set_option autoImplicit false
namespace Coelestis.SolidState

example (i : Fin 32) (R : Matrix (Fin 3) (Fin 3) ℝ) (hr : R ∈ cpgRealSet i)
    (hd : R.det = 1) (ht : R.trace = 2) : R ^ 6 = 1 := by
  have hz := cpg_integral_trace _ (cpgRealSet_preservesLattice i) R hr
  rcases cpg_rotation_powers R (cpgRealSet_orthogonal i R hr) hd hz with
    h | h | h | h | h
  · linarith [h.1]
  · linarith [h.1]
  · linarith [h.1]
  · linarith [h.1]
  · exact h.2

-- Tetrahedral and hexagonal dihedral groups have equal order and distinct pole data.
example : cpgPoleRows 9 = (12,1,2,0,0) ∧ cpgPoleRows 8 = (12,2,0,0,1) := by decide
example : ∃ i : Fin 11, cpgPoleRows i = (24,1,1,1,0) :=
  cpg_pole_rows 24 1 1 1 0 (by decide) (by decide)
example : ¬ ∃ i : Fin 11, cpgPoleRows i = (60,1,1,0,0) := by decide

end Coelestis.SolidState
