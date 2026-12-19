import Coelestis.Symmetry.GreatOrthogonality
import CoelestisTest.Symmetry.IsotypicProjector

/-!
# Tests for SY-18

Use the trivial and sign representations of the two-element permutation group.
Their coefficient sums are zero across the two inequivalent irreducibles and two
for the trivial irrep paired with itself. The sign coefficient at the transposition
is minus one in the singleton orthonormal basis of `ℂ`.
-/

set_option autoImplicit false

open scoped BigOperators ComplexConjugate InnerProductSpace
open Representation

namespace Coelestis.Symmetry.Test

private noncomputable abbrev unitBasis : OrthonormalBasis Unit ℂ ℂ :=
  OrthonormalBasis.singleton Unit ℂ

private theorem trivRep_preserves_inner (g : Equiv.Perm (Fin 2)) (x y : ℂ) :
    ⟪trivRep g x, trivRep g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  simp [trivRep, Representation.trivial_apply]

example : ⟪unitBasis (), signRep (Equiv.swap 0 1) (unitBasis ())⟫_ℂ = -1 := by
  simp [signRep_apply, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide)]

example :
    (∑ g : Equiv.Perm (Fin 2),
      conj ⟪unitBasis (), trivRep g (unitBasis ())⟫_ℂ *
        ⟪unitBasis (), signRep g (unitBasis ())⟫_ℂ) = 0 := by
  have := isEmpty_equiv_triv_sign
  exact sum_matrixCoeff_mul_conj_eq_zero trivRep signRep trivRep_preserves_inner
    unitBasis unitBasis () () () ()

example :
    (∑ g : Equiv.Perm (Fin 2),
      conj ⟪unitBasis (), trivRep g (unitBasis ())⟫_ℂ *
        ⟪unitBasis (), trivRep g (unitBasis ())⟫_ℂ) = 2 := by
  rw [sum_matrixCoeff_mul_conj_eq_kronecker trivRep trivRep_preserves_inner]
  simp [card_perm_two, Module.finrank_self]

end Coelestis.Symmetry.Test
