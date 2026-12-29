import CoelestisStatements.SolidState.SellingHolohedry
import CoelestisStatements.SolidState.TriclinicConventionalCellAssembly

/-!
# Arithmetic conjugacy in physical and conventional coordinates (SS-11)

Arithmetic equivalence carries the lattice and conjugates its entire linear
holohedry. Pulling two lattices and the two groups back by their own real
coordinate frames preserves this relation in both directions. Identical
normalized lattice and action sets therefore give actual arithmetic
equivalence even for different physical metrics.

For order-two lattices the entire action set is identity and inversion.
It has this same form in every real basis, and the integer lattice
coordinates in a primitive basis are independent of the metric. The
triclinic case gives an unconditional same-type equivalence.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)

section Frames
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The transported action of a real linear coordinate equivalence. -/
def conjugatedLatticeAction (e : E ≃ₗ[ℝ] F) (g : E → E) : F → F :=
  e ∘ g ∘ e.symm

/-- Arithmetic equivalence of two lattices with their full action sets in a common ambient
real vector space. -/
def LinearLatticeArithmeticEquiv (L K : Set E) (G H : Set (E → E)) : Prop :=
  ∃ e : E ≃ₗ[ℝ] E, e '' L = K ∧ conjugatedLatticeAction e '' G = H

end Frames

/-- The underlying functions of the actual linear lattice isometries. -/
def actualLatticeActions (L : Submodule ℤ E3) : Set (E3 → E3) :=
  Set.range (fun f : LatticeIsometry L => (f.val : E3 → E3))

/-- Arithmetic equivalence of actual rank-three Euclidean lattices. -/
def ActualLatticeArithmeticEquiv (L K : Submodule ℤ E3) : Prop :=
  LinearLatticeArithmeticEquiv (L : Set E3) (K : Set E3) (actualLatticeActions L) (actualLatticeActions K)

section Frames
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Arithmetic equivalence is invariant under independently chosen real coordinate frames. -/
theorem linear_lattice_arithmetic_equiv_in_frames
    (p q : E ≃ₗ[ℝ] F) (L K : Set E) (G H : Set (E → E)) :
    LinearLatticeArithmeticEquiv
      (p '' L) (q '' K) (conjugatedLatticeAction p '' G) (conjugatedLatticeAction q '' H) ↔
      LinearLatticeArithmeticEquiv L K G H := by
  sorry

end Frames

/-- Physical arithmetic equivalence holds exactly when the two normalized grids and
their complete normalized action sets are arithmetically equivalent. -/
theorem actual_lattice_arithmetic_equiv_in_frames
    (L K : Submodule ℤ E3) (p q : V3 ≃ₗ[ℝ] E3)
    (S T : Set V3) (G H : Set (V3 → V3))
    (hL : p '' S = (L : Set E3)) (hK : q '' T = (K : Set E3))
    (hG : conjugatedLatticeAction p '' G = actualLatticeActions L)
    (hH : conjugatedLatticeAction q '' H = actualLatticeActions K) :
    ActualLatticeArithmeticEquiv L K ↔ LinearLatticeArithmeticEquiv S T G H := by
  sorry

/-- Identical normalized lattice and holohedry action sets supply a genuine
arithmetic equivalence of the physical lattices. -/
theorem actual_lattice_arithmetic_equiv_of_same_frame_model
    (L K : Submodule ℤ E3) (p q : V3 ≃ₗ[ℝ] E3) (S : Set V3) (G : Set (V3 → V3))
    (hL : p '' S = (L : Set E3)) (hK : q '' S = (K : Set E3))
    (hG : conjugatedLatticeAction p '' G = actualLatticeActions L)
    (hH : conjugatedLatticeAction q '' G = actualLatticeActions K) :
    ActualLatticeArithmeticEquiv L K := by
  sorry

/-- Arithmetic equivalence of actual lattices preserves their full holohedry orders. -/
theorem actual_lattice_arithmetic_equiv_holohedry_order
    (L K : Submodule ℤ E3) (h : ActualLatticeArithmeticEquiv L K) :
    Nat.card (LatticeIsometry L) = Nat.card (LatticeIsometry K) := by
  sorry

/-- Any two actual order-two lattices are arithmetically equivalent by their
primitive basis map and common full normalized action of identity and inversion. -/
theorem triclinic_same_arithmetic_type (b c : Module.Basis (Fin 3) ℝ E3)
    (hb : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 2)
    (hc : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range c))) = 2) :
    ActualLatticeArithmeticEquiv (Submodule.span ℤ (Set.range b)) (Submodule.span ℤ (Set.range c)) := by
  sorry

end Coelestis.SolidState
