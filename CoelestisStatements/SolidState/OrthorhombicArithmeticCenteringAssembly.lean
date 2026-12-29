import CoelestisStatements.SolidState.OrthorhombicCentering

/-!
# Arithmetic invariance of orthorhombic centring (SS-11)

The full diagonal sign group singles out the three axial lines. A real linear
map of normalized integer lattices intertwining the full groups must therefore
permute the lines, and the primitive axial translations fix the absolute scale
on each line. The resulting signed permutation induces a permutation of the
half-grid centring offsets. This uses the lattice and its linear holohedry,
the two structures carried by an integral conjugacy in primitive bases.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.SolidState

local notation "V" => (Fin 3 → ℝ)
local notation "Parity" => (Fin 3 → Fin 2)

/-- Convert the three tuple coordinates of an orthorhombic residue to an indexed residue. -/
def orthoIndexedResidue (u : OrthoParity) : Parity :=
  ![u.1, u.2.1, u.2.2]

/-- Half-grid with the given centring offsets in units of the three pure axial periods. -/
def orthoNormalizedGrid (S : Set Parity) : Set V :=
  {x | ∃ (n : Fin 3 → ℤ) (u : Parity), u ∈ S ∧ ∀ i, x i = n i + orthoHalf (u i)}

/-- Independent sign changes of the three Cartesian coordinates. -/
def orthoSign (s : Fin 3 → Bool) (x : V) : V :=
  fun i => if s i then -x i else x i

/-- Arithmetic equivalence in normalized conventional coordinates preserves both the lattice
and the full diagonal sign group by conjugation. -/
def OrthoArithmeticEquiv (S T : Set Parity) : Prop :=
  ∃ e : V ≃ₗ[ℝ] V, e '' orthoNormalizedGrid S = orthoNormalizedGrid T ∧
    (fun f : V → V => e ∘ f ∘ e.symm) '' Set.range orthoSign = Set.range orthoSign

/-- Admissible centring contains the origin and has no pure axial half-shift. -/
def OrthoAxisPrimitive (S : Set Parity) : Prop :=
  0 ∈ S ∧ ∀ i : Fin 3, Pi.single i (1 : Fin 2) ∉ S

/-- The four orthorhombic centring representatives P, I, F and C in that order. -/
def orthoStandardCenters (k : Fin 4) : Set Parity :=
  orthoIndexedResidue '' (![orthoP, orthoI, orthoF, orthoC] k)

theorem orthorhombic_arithmetic_centering_perm (S T : Set Parity)
    (hS : OrthoAxisPrimitive S) (hT : OrthoAxisPrimitive T)
    (h : OrthoArithmeticEquiv S T) :
    ∃ σ : Equiv.Perm (Fin 3), (fun u : Parity => u ∘ σ.symm) '' S = T := by
  sorry

theorem orthorhombic_arithmetic_centering_of_perm (S T : Set Parity)
    (σ : Equiv.Perm (Fin 3)) (h : (fun u : Parity => u ∘ σ.symm) '' S = T) :
    OrthoArithmeticEquiv S T := by
  sorry

theorem ortho_standard_centers_axis_primitive (k : Fin 4) :
    OrthoAxisPrimitive (orthoStandardCenters k) := by
  sorry

theorem ortho_standard_center_add (k : Fin 4) (u v : Parity)
    (hu : u ∈ orthoStandardCenters k) (hv : v ∈ orthoStandardCenters k) :
    u + v ∈ orthoStandardCenters k := by
  sorry

theorem orthorhombic_standard_centerings_arithmetic_iff (i j : Fin 4) :
    OrthoArithmeticEquiv (orthoStandardCenters i) (orthoStandardCenters j) ↔ i = j := by
  sorry

end Coelestis.SolidState
