import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RepresentationTheory.Irreducible

/-!
# Great orthogonality of matrix coefficients (SY-18)

Let a finite group act on finite-dimensional complex inner-product spaces by irreducible
representations. In orthonormal bases, the unnormalized sum of the conjugate of one
matrix coefficient times another vanishes for inequivalent representations when the
conjugated representation preserves the inner product. Within one unitary representation
and one basis, the sum is the group order divided by the dimension times the row and
column Kronecker deltas.

The proof averages a rank-one operator over the group to obtain an intertwiner and
uses Schur's lemma. In the self case, trace invariance fixes the scalar.
This formulation concerns finite groups and does not address completeness.
-/

set_option autoImplicit false

open scoped BigOperators ComplexConjugate InnerProductSpace
open Representation

namespace Coelestis.Symmetry

variable {G V W ι κ : Type*} [Group G] [Fintype G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [Fintype ι] [Fintype κ]

/-- Matrix coefficients of inequivalent irreducible representations are orthogonal when
the conjugated representation preserves the inner product. -/
theorem sum_matrixCoeff_mul_conj_eq_zero
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) [ρ.IsIrreducible] [σ.IsIrreducible]
    [IsEmpty (ρ.Equiv σ)] (hρ : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (b : OrthonormalBasis ι ℂ V) (c : OrthonormalBasis κ ℂ W) (i j : ι) (k l : κ) :
    (∑ g : G, conj ⟪b i, ρ g (b j)⟫_ℂ * ⟪c k, σ g (c l)⟫_ℂ) = 0 := by
  sorry

open scoped Classical in
/-- In one unitary irrep, the coefficient norms squared are the group order divided by
the representation dimension. Distinct coefficients in the same basis are orthogonal. -/
theorem sum_matrixCoeff_mul_conj_eq_kronecker
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (hρ : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (b : OrthonormalBasis ι ℂ V) (i j k l : ι) :
    (∑ g : G, conj ⟪b i, ρ g (b j)⟫_ℂ * ⟪b k, ρ g (b l)⟫_ℂ) =
      if i = k ∧ j = l then (Fintype.card G : ℂ) / Module.finrank ℂ V else 0 := by
  sorry

end Coelestis.Symmetry
