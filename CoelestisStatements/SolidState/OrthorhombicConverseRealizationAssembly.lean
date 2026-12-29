import CoelestisStatements.SolidState.OrthorhombicArithmeticCenteringAssembly
import CoelestisStatements.SolidState.SellingHolohedry

/-!
# Exact orthorhombic realizations of the four centring types (SS-11)

For axial periods 1, 3 and 9, the normalized half-grid is a discrete full-rank
integer module. The lengths of short lattice vectors force each isometry to
preserve the first axis and the first two axes as a plane. Orthogonality then
gives exactly the eight independent sign changes. The construction obtains
a primitive integer basis, so each of P, I, F and C is realized by a lattice
in the same rank-three basis setting as the conventional-cell exhaustion.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped BigOperators RealInnerProductSpace

namespace Coelestis.SolidState

local notation "V" => (Fin 3 → ℝ)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Parity" => (Fin 3 → Fin 2)
local notation "cartesian" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

def orthoSeparatedPeriods : V := ![1, 3, 9]

/-- A normalized coordinate triple placed in the rectangular cell of axial periods
one, three, and nine. -/
noncomputable def orthoSeparatedPlacement (x : V) : E3 :=
  WithLp.toLp 2 (fun i => orthoSeparatedPeriods i * x i)

/-- Each of P, I, F and C occurs with exactly eight actual lattice isometries, in the
integral span of a real basis of Euclidean three-space. -/
theorem orthorhombic_standard_centerings_realized (k : Fin 4) :
    ∃ b : Module.Basis (Fin 3) ℝ E3,
      (Submodule.span ℤ (Set.range b) : Set E3) =
        orthoSeparatedPlacement '' orthoNormalizedGrid (orthoStandardCenters k) ∧
      Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 8 ∧
      Set.range (fun f : LatticeIsometry (Submodule.span ℤ (Set.range b)) =>
        fun x : E3 => (f.val x).ofLp) =
        Set.range (fun s : Fin 3 → Bool => fun x : E3 => orthoSign s x.ofLp) := by
  sorry

end Coelestis.SolidState
