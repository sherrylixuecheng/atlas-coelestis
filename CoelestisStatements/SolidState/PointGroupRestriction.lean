import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.GroupAction.CardCommute
import CoelestisStatements.SolidState.PointGroupSigns

/-!
# SS-12 · Restrictions before choosing any representative

An integral trace and the identity tr(R²) = tr(R)² − 2 tr(R) for proper rotations
give the five possible traces. The matrix identities below do not assume that R
is one of the listed matrices. The orbit calculation is conditional on the
pole-counting identity and the orders of the pole stabilizers.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Coelestis.SolidState
open scoped Matrix
local notation "RM" => Matrix (Fin 3) (Fin 3) ℝ

/-- The lattice makes the trace integral even in a nonorthonormal lattice basis. -/
theorem cpg_integral_trace (G : Set RM) (hl : CpgPreservesLattice G)
    (R : RM) (hr : R ∈ G) : ∃ z : ℤ, R.trace = (z : ℝ) := by
  sorry

/-- Three-dimensional proper crystallographic rotations, by trace.
The powers are annihilating powers, with the trace included to distinguish the rows. -/
theorem cpg_rotation_powers (R : RM) (hu : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hd : R.det = 1) (hz : ∃ z : ℤ, R.trace = (z : ℝ)) :
    (R.trace = 3 ∧ R = 1) ∨ (R.trace = -1 ∧ R ^ 2 = 1) ∨
    (R.trace = 0 ∧ R ^ 3 = 1) ∨ (R.trace = 1 ∧ R ^ 4 = 1) ∨
    (R.trace = 2 ∧ R ^ 6 = 1) := by
  sorry

/-- Counts of pole orbits with stabilizers of orders 2, 3, 4 and 6, respectively.
The rows follow cpgRotationIndex. The first coordinate is the group order. -/
def cpgPoleRows : Fin 11 → ℕ × ℕ × ℕ × ℕ × ℕ :=
  ![(1,0,0,0,0), (2,2,0,0,0), (4,3,0,0,0), (4,0,0,2,0),
    (8,2,0,1,0), (3,0,2,0,0), (6,2,1,0,0), (6,0,0,0,2),
    (12,2,0,0,1), (12,1,2,0,0), (24,1,1,1,0)]

/-- Exhaust the arithmetic of the pole-counting identity, scaled by twelve.
The size bound for order-six stabilizers excludes the spurious pair (2,6) at order 3.
This lemma does not infer conjugacy from orbit counts. -/
theorem cpg_pole_rows (n a b c d : ℕ)
    (hcount : n * (6*a + 8*b + 9*c + 10*d) + 24 = 24*n)
    (hsize : d ≠ 0 → 6 ≤ n) :
    ∃ i : Fin 11, cpgPoleRows i = (n,a,b,c,d) := by
  sorry

section PoleAction
open MulAction Fintype
variable (K X : Type*) [Group K] [Fintype K] [Fintype X] [MulAction K X]
local notation "Ω" => Quotient (orbitRel K X)

/-- Number of pole orbits whose stabilizer has order m. -/
noncomputable def cpgOrbitCount [Fintype Ω] [∀ x : X, Fintype (stabilizer K x)] (m : ℕ) : ℕ :=
  ∑ w : Ω, if card (stabilizer K w.out) = m then 1 else 0

variable [∀ x : X, Fintype (stabilizer K x)] [∀ g : K, Fintype (fixedBy X g)]

/-- Burnside counting and orbit-stabilizer leave exactly the eleven numerical possibilities
for any finite pole action satisfying the two stated geometric conditions. -/
theorem cpg_pole_action [Fintype Ω]
    (hfix : ∀ g : K, g ≠ 1 → card (fixedBy X g) = 2)
    (hst : ∀ x : X, card (stabilizer K x) = 2 ∨ card (stabilizer K x) = 3 ∨
      card (stabilizer K x) = 4 ∨ card (stabilizer K x) = 6) :
    ∃ i : Fin 11, cpgPoleRows i = (card K, cpgOrbitCount K X 2, cpgOrbitCount K X 3,
      cpgOrbitCount K X 4, cpgOrbitCount K X 6) := by
  sorry

/-- A nontrivial cyclic group acting faithfully by lattice-preserving rotations
has one of the four allowed nontrivial orders. -/
theorem cpg_cyclic_order {K : Type*} [Group K] [Fintype K] (ρ : K →* RM)
    (hinj : Function.Injective ρ) (hu : ∀ g, ρ g ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hd : ∀ g, (ρ g).det = 1) (hl : CpgPreservesLattice (Set.range ρ))
    (hc : IsCyclic K) (hnt : 1 < Fintype.card K) :
    Fintype.card K = 2 ∨ Fintype.card K = 3 ∨ Fintype.card K = 4 ∨ Fintype.card K = 6 := by
  sorry

/-- Apply the trace restriction to each pole stabilizer before counting orbits.
The geometric hypotheses concern fixed points and cyclicity, not group orders. -/
theorem cpg_rotation_action [Fintype Ω] (ρ : K →* RM) (hinj : Function.Injective ρ)
    (hu : ∀ g, ρ g ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hd : ∀ g, (ρ g).det = 1) (hl : CpgPreservesLattice (Set.range ρ))
    (hfix : ∀ g : K, g ≠ 1 → card (fixedBy X g) = 2)
    (hcyc : ∀ x : X, IsCyclic (stabilizer K x))
    (hnt : ∀ x : X, 1 < card (stabilizer K x)) :
    ∃ i : Fin 11, cpgPoleRows i = (card K, cpgOrbitCount K X 2, cpgOrbitCount K X 3,
      cpgOrbitCount K X 4, cpgOrbitCount K X 6) := by
  sorry
end PoleAction

end Coelestis.SolidState
