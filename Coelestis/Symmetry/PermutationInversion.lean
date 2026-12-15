import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# SY-15 · Longuet-Higgins permutation–inversion symmetry

For finitely many isotope species, each with a finite set of labelled nuclei, the complete
nuclear permutation–inversion group is the product of the species' permutation groups with
the two-element inversion group. The inversion component denotes simultaneous inversion of
all particle positions about the centre of mass. A supplied action on accessible components
and an equivariant map from configurations to those components model feasibility. Two
configurations are mutually accessible when the map assigns them the same component.
A feasible operation sends a reference configuration to its own component. The stabilizer
of that component gives a subgroup, whose order divides that of the complete group.

A multiplicative representation of the complete group acts in the operator monoid.
When the Hamiltonian commutes with all pure nuclear permutations and pure inversion, it
commutes with the feasible subgroup. This takes component assignments and the symmetry of
the generating operators as inputs. Barrier heights, experimental time scales, the
construction of a molecular Hamiltonian, operator domains and linear-molecule extensions
are outside this discrete model. See Longuet-Higgins (1963), §1, doi:10.1080/00268976300100501.

Proof sketch: equivariance converts accessibility into the stabilizer condition.
Lagrange's theorem applies because the stabilizer is a subgroup of the finite direct product.
Every operation factors into a pure permutation and either the identity or inversion, so the
commutation assumptions pass to each product.

Catalogue: SY-15 (SY-15.1–SY-15.3).
-/

namespace Coelestis.Symmetry

/-- Permutations within each species, with an independent inversion flag in `{1, -1}`. -/
abbrev PermutationInversion {S : Type*} (N : S → Type*) :=
  (∀ s, Equiv.Perm (N s)) × ℤˣ

variable {S : Type*} {N : S → Type*} {X C : Type*}

/-- The permutations and permutation–inversions stabilizing an accessible component. -/
def molecularSymmetryGroup [MulAction (PermutationInversion N) C] (component : C) :
    Subgroup (PermutationInversion N) :=
  MulAction.stabilizer (PermutationInversion N) component

/-- **SY-15.1.** A permutation–inversion belongs to the component's symmetry subgroup
exactly when its image of the reference configuration is in the same component. -/
theorem mem_molecularSymmetryGroup_iff [MulAction (PermutationInversion N) X]
    [MulAction (PermutationInversion N) C] (componentOf : X → C)
    (hEquivariant : ∀ (g : PermutationInversion N) (x : X),
      componentOf (g • x) = g • componentOf x)
    (reference : X) (g : PermutationInversion N) :
    g ∈ molecularSymmetryGroup (N := N) (componentOf reference) ↔
      componentOf (g • reference) = componentOf reference := by
  rw [molecularSymmetryGroup, MulAction.mem_stabilizer_iff, hEquivariant]

/-- **SY-15.2.** The order of the molecular symmetry subgroup divides
twice the product of the factorials of the numbers of nuclei of each species. -/
theorem molecularSymmetryGroup_card_dvd [Fintype S] [∀ s, Fintype (N s)]
    [MulAction (PermutationInversion N) C] (component : C) :
    Nat.card (molecularSymmetryGroup (N := N) component) ∣
      2 * ∏ s : S, (Fintype.card (N s)).factorial := by
  classical
  have order : Nat.card (PermutationInversion N) =
      2 * ∏ s : S, (Fintype.card (N s)).factorial := by
    rw [Nat.card_eq_fintype_card]
    simp [PermutationInversion, Fintype.card_prod, Fintype.card_perm, Nat.mul_comm]
  rw [← order]
  exact Subgroup.card_subgroup_dvd_card _

/-- **SY-15.3.** In a representation, invariance under pure nuclear permutations and
inversion implies commutation with every feasible permutation–inversion. -/
theorem molecularSymmetryGroup_commutes [MulAction (PermutationInversion N) C]
    {A : Type*} [Monoid A] (ρ : PermutationInversion N →* A) (H : A)
    (hPerm : ∀ p : (∀ s, Equiv.Perm (N s)), Commute H (ρ (p, 1)))
    (hInversion : Commute H (ρ (1, -1))) (component : C)
    (g : molecularSymmetryGroup (N := N) component) :
    Commute H (ρ g.val) := by
  have hInversionPower (i : ℤˣ) : Commute H (ρ (1, i)) := by
    rcases Int.units_eq_one_or i with rfl | rfl
    · exact hPerm 1
    · exact hInversion
  have factor : (g.val.1, 1) * (1, g.val.2) = g.val := by simp
  rw [← factor, map_mul]
  exact (hPerm g.val.1).mul_right (hInversionPower g.val.2)

end Coelestis.Symmetry
