import CoelestisStatements.SolidState.PointGroupLifts

/-!
# SS-12 · Signed lifts over the eleven standard rotation images

Two generators suffice for each row. For each of the four sign choices either
a word gives inversion, or a list of words covers the rotation image up to sign.
In the latter case the two inclusions after an explicit orthogonal change of
basis are checked on integer matrices. The two planar changes by 45° and 30°
are split into a planar part and an axial part to keep the checks integral.
This result takes a conjugacy for the rotation image as input.
-/

set_option autoImplicit false
namespace Coelestis.SolidState
open scoped Matrix
local notation "RM" => Matrix (Fin 3) (Fin 3) ℝ

/-- Every lift, including the nontrivial signs, is classified once the rotation image is. -/
theorem cpg_classification_of_rotation_image (G : Set RM)
    (hf : G.Finite) (ho : (1 : RM) ∈ G) (hm : ∀ R ∈ G, ∀ S ∈ G, R * S ∈ G)
    (hu : ∀ R ∈ G, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (i : Fin 11) (hr : CpgConj (cpgRotations G) (cpgRealSet (cpgRotationIndex i))) :
    ∃! k : Fin 32, CpgConj G (cpgRealSet k) := by
  sorry

end Coelestis.SolidState
