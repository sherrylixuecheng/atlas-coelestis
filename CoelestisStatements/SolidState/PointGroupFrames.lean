import CoelestisStatements.SolidState.PointGroupPoles
import Mathlib.Data.Set.Card

/-!
# SS-12 · Orthogonal frames for the ten nontrivial rotation profiles

The polar stabilizer supplies an axial generator. For a dihedral group take
the axis of an element exchanging the poles as the first basis vector.
In the two cubic cases a threefold rotation cycles an orthonormal triple.
The orientation of the transverse plane need not be chosen in advance:
either the generator or its inverse has the listed sense. Integer words
give containment of every listed matrix, and equal orders give equality.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace Coelestis.SolidState
open Matrix MulAction
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-- Orthogonal conjugacy for each rotation profile. In the two cubic rows the
orbit of the distinguished pole gives the six signed coordinate vectors. -/
theorem cpg_rotation_frame {K : Type*} [Group K] [Fintype K] (ρ : K →* M3)
    (hi : Function.Injective ρ) (hu : ∀ g, ρ g ∈ orthogonalGroup (Fin 3) ℝ)
    (hd : ∀ g, (ρ g).det = 1) (hl : CpgPreservesLattice (Set.range ρ))
    (i : Fin 11) (hr : CpgHasPoleRow ρ i) :
    CpgConj (Set.range ρ) (cpgRealSet (cpgRotationIndex i)) := by
  sorry

/-- **The 32 crystallographic point groups.** Every finite subgroup of `O(3)` that preserves a
rank-3 lattice is conjugate in `O(3)` to exactly one of the 32 representatives. -/
theorem cpg_classification (G : Set (Matrix (Fin 3) (Fin 3) ℝ)) (hFinite : G.Finite)
    (hOne : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ G) (hMul : ∀ R ∈ G, ∀ S ∈ G, R * S ∈ G)
    (hOrth : ∀ R ∈ G, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hLattice : CpgPreservesLattice G) :
    ∃! k : Fin 32, CpgConj G (cpgRealSet k) := by
  sorry

end Coelestis.SolidState
