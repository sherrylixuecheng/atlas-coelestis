import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# CM-38 · Linear Darboux theorem: symplectic bases (statement)

Let `V` be a finite-dimensional vector space over a field `K` and `B` a bilinear form on `V`
that is alternating (`B x x = 0`) and nondegenerate. Then `dim V = 2n` is even and `V` has a
basis `(q₁, …, qₙ, p₁, …, pₙ)` in which the Gram matrix of `B` is Mathlib's standard
`Matrix.J = [[0, -1], [1, 0]]`, i.e. `B(qᵢ, qⱼ) = B(pᵢ, pⱼ) = 0`, `B(pᵢ, qⱼ) = δᵢⱼ`. In the
coordinates `(q, p)` dual to this basis, `B = Σᵢ dpᵢ ∧ dqᵢ`.

This is the linear-algebra (pointwise) version of Darboux's theorem, the base case of the
manifold theorem named by catalogue entry CM-25. Not covered: the local manifold statement
(a closed nondegenerate 2-form has local coordinates with `ω = Σ dpᵢ ∧ dqᵢ`) and the Moser
path method; Mathlib at the pinned version lacks the Poincaré lemma and smooth flows of
time-dependent vector fields that the proof needs.

**Proof sketch.** Induction on the dimension of a subspace `W` on which `B` is nondegenerate.
If `W ≠ 0`, pick `w ≠ 0` in `W` and `v ∈ W` with `B w v ≠ 0`; set `p = v`,
`q = -(B w v)⁻¹ • w`, so `B p q = 1`. The `B`-orthogonal of `{q, p}` inside `W` is a strictly
smaller subspace on which `B` is still nondegenerate, and every `z ∈ W` decomposes as
`z' + B(p, z) q - B(q, z) p` with `z'` in it. Prepend `(q, p)` to the family given by the
induction hypothesis. The pairing relations then give linear independence, so the family is a
basis of `V`.

Catalogue: CM-38 (linear base case of CM-25).
-/

namespace Coelestis.ClassicalMechanics

open Module Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Linear Darboux theorem.** A nondegenerate alternating bilinear form on a
finite-dimensional vector space has a basis indexed by `Fin n ⊕ Fin n` (coordinates `(q, p)`)
in which its Gram matrix is the standard symplectic matrix `J = [[0, -1], [1, 0]]`, and the
dimension is `2n`. -/
theorem exists_darboux_basis [FiniteDimensional K V] (B : LinearMap.BilinForm K V)
    (hAlt : B.IsAlt) (hNondeg : B.Nondegenerate) :
    ∃ n : ℕ, finrank K V = 2 * n ∧
      ∃ b : Basis (Fin n ⊕ Fin n) K V, LinearMap.BilinForm.toMatrix b B = J (Fin n) K := by
  sorry

/-- A finite-dimensional vector space carrying a nondegenerate alternating bilinear form (a
symplectic vector space) has even dimension. -/
theorem finrank_even_of_symplectic [FiniteDimensional K V] (B : LinearMap.BilinForm K V)
    (hAlt : B.IsAlt) (hNondeg : B.Nondegenerate) : Even (finrank K V) := by
  sorry

end Coelestis.ClassicalMechanics
