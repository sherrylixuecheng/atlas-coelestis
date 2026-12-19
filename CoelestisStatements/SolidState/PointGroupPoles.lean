import Mathlib.Data.Set.Finite.Lattice
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Data.Complex.Basic
import CoelestisStatements.SolidState.PointGroupRestriction
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# SS-12 · Poles of a proper rotation

In odd dimension one is an eigenvalue. Two independent fixed vectors would
give a third fixed vector by the cross product, forcing the identity.
A nonidentity rotation in three dimensions has exactly one pair of antipodal
fixed points on the unit sphere.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Coelestis.SolidState
open Matrix
local notation "RM" => Matrix (Fin 3) (Fin 3) ℝ
local notation "V3" => Fin 3 → ℝ

theorem cpg_rows_mul (R : RM) (u v w : V3) :
    Matrix.of ![u,v,w] * Rᵀ = Matrix.of ![R *ᵥ u, R *ᵥ v, R *ᵥ w] := by
  sorry

theorem cpg_cross_transport (R : RM) (hd : R.det = 1)
    (hu : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v w : V3) :
    R *ᵥ (v ⨯₃ w) = (R *ᵥ v) ⨯₃ (R *ᵥ w) := by
  sorry

theorem cpg_transverse (v : V3) (hv : v ⬝ᵥ v = 1) :
    ∃ x : V3, v ⬝ᵥ x = 0 ∧ x ≠ 0 := by
  sorry

/-- Every nonidentity proper rotation fixes exactly the two unit vectors on its axis. -/
theorem cpg_two_poles (R : RM) (hu : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hd : R.det = 1) (hne : R ≠ 1) :
    ∃ v : V3, v ≠ -v ∧ ∀ w : V3, (w ⬝ᵥ w = 1 ∧ R *ᵥ w = w) ↔ w = v ∨ w = -v := by
  sorry

/-- A finite faithful group of proper rotations with a common unit pole is cyclic.
The coordinates in the perpendicular plane give an injective complex character. -/
theorem cpg_axis_cyclic {K : Type*} [Group K] [Finite K] (ρ : K →* RM)
    (hinj : Function.Injective ρ) (hu : ∀ g, ρ g ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hd : ∀ g, (ρ g).det = 1) (v : V3) (hv : v ⬝ᵥ v = 1)
    (hfix : ∀ g, ρ g *ᵥ v = v) : IsCyclic K := by
  sorry

section ActualPoles
open MulAction
variable {K : Type*} [Group K] [Fintype K]

/-- The sphere points fixed by some nonidentity element. -/
def cpgPoleSet (ρ : K →* RM) : Set (V3) :=
  {v | v ⬝ᵥ v = 1 ∧ ∃ g : K, g ≠ 1 ∧ ρ g *ᵥ v = v}

/-- Realize a row of the orbit table by the actual action on the sphere. -/
def CpgHasPoleRow (ρ : K →* RM) (i : Fin 11) : Prop :=
  ∃ (ft : Fintype (cpgPoleSet ρ)) (act : MulAction K (cpgPoleSet ρ)),
    letI := ft
    letI := act
    ∃ (fq : Fintype (Quotient (orbitRel K (cpgPoleSet ρ))))
      (fs : ∀ x : cpgPoleSet ρ, Fintype (stabilizer K x)),
    letI := fq
    letI := fs
    (∀ (g : K) (x : cpgPoleSet ρ), (g • x).val = ρ g *ᵥ x.val) ∧
    cpgPoleRows i = (Fintype.card K, cpgOrbitCount K (cpgPoleSet ρ) 2,
      cpgOrbitCount K (cpgPoleSet ρ) 3, cpgOrbitCount K (cpgPoleSet ρ) 4,
      cpgOrbitCount K (cpgPoleSet ρ) 6)

/-- Every faithful finite lattice rotation group realizes one of the eleven rows.
No pole-action or stabilizer hypotheses are required. -/
theorem cpg_pole_exhaustion (ρ : K →* RM) (hinj : Function.Injective ρ)
    (hu : ∀ g, ρ g ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hd : ∀ g, (ρ g).det = 1) (hl : CpgPreservesLattice (Set.range ρ)) :
    ∃ i : Fin 11, CpgHasPoleRow ρ i := by
  sorry
end ActualPoles

/-- In the original SS-12 setting the actual rotation image, with its given matrices,
realizes one of the eleven orbit profiles. This does not identify an orthogonal frame. -/
theorem cpg_rotation_table (G : Set RM) (hf : G.Finite) (ho : (1 : RM) ∈ G)
    (hm : ∀ R ∈ G, ∀ S ∈ G, R * S ∈ G)
    (hu : ∀ R ∈ G, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hl : CpgPreservesLattice G) :
    ∃ H : Subgroup (Matrix.orthogonalGroup (Fin 3) ℝ), ∃ ft : Fintype H,
      letI := ft
      let ρ := (Matrix.orthogonalGroup (Fin 3) ℝ).subtype.comp H.subtype
      Set.range ρ = cpgRotations G ∧ ∃ i : Fin 11, CpgHasPoleRow ρ i := by
  sorry

/-- Row zero has the trivial rotation image. Its only lifts are the identity
and the inversion group. The argument uses the order in the row, not a
preassigned representative of the group. -/
theorem cpg_trivial_rotation_frame {K : Type*} [Group K] [Fintype K] (ρ : K →* RM)
    (hr : CpgHasPoleRow ρ 0) :
    CpgConj (Set.range ρ) (cpgRealSet (cpgRotationIndex 0)) := by
  sorry

end Coelestis.SolidState
