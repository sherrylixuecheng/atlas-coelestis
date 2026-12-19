import CoelestisStatements.SolidState.CrystallographicPointGroups

/-!
# SS-12 · Reduction to rotations

Adjoin inversion and retain the proper rotations. In dimension three exactly one of
R and -R is proper for orthogonal R. The lattice is unchanged. Both signs occur
above each rotation if inversion belongs to the original group, otherwise exactly
one occurs. This does not enumerate the rotation groups or their possible lifts.
-/

set_option autoImplicit false
namespace Coelestis.SolidState
open scoped Matrix
local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℝ

/-- Proper part after adjoining central inversion. -/
def cpgRotations (G : Set Mat₃) : Set Mat₃ :=
  {R | R.det = 1 ∧ (R ∈ G ∨ -R ∈ G)}

/-- Every original element lies over a rotation, including improper elements. -/
theorem cpg_rotation_cover (G : Set Mat₃)
    (hOrth : ∀ R ∈ G, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (R : Mat₃) (hR : R ∈ G) :
    R ∈ cpgRotations G ∨ -R ∈ cpgRotations G := by
  sorry

/-- The rotation image is a finite multiplicatively closed set in SO(3) preserving
the same lattice. The determinant condition is part of membership. -/
theorem cpg_rotation_reduction (G : Set Mat₃) (hFinite : G.Finite) (hOne : (1 : Mat₃) ∈ G)
    (hMul : ∀ R ∈ G, ∀ S ∈ G, R * S ∈ G)
    (hOrth : ∀ R ∈ G, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hLattice : CpgPreservesLattice G) :
    (cpgRotations G).Finite ∧ (1 : Mat₃) ∈ cpgRotations G ∧
    (∀ R ∈ cpgRotations G, ∀ S ∈ cpgRotations G, R * S ∈ cpgRotations G) ∧
    (∀ R ∈ cpgRotations G, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) ∧
    CpgPreservesLattice (cpgRotations G) := by
  sorry

/-- For each rotation both lifts occur exactly when the original group contains
inversion. Otherwise membership in the rotation image guarantees a single lift. -/
theorem cpg_rotation_both_iff (G : Set Mat₃) (hFinite : G.Finite) (hOne : (1 : Mat₃) ∈ G)
    (hMul : ∀ R ∈ G, ∀ S ∈ G, R * S ∈ G)
    (hOrth : ∀ R ∈ G, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (R : Mat₃) (hR : R ∈ cpgRotations G) :
    (R ∈ G ∧ -R ∈ G) ↔ (-1 : Mat₃) ∈ G := by
  sorry

end Coelestis.SolidState
