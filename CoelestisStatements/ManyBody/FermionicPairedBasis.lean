import CoelestisStatements.ManyBody.FermionicAntiunitaryPairs

/-!
# MB-19 · Orthonormal basis of antiunitary pairs

For a finite-dimensional space with an antiunitary J squaring to −1, split
off one orthonormal pair and recur on its invariant orthogonal complement.
The resulting basis fills the entire space. In this basis J has identical
two-dimensional skew blocks followed by coordinate conjugation. The input
can be a single normalized positive fermionic singular-value block.
-/

set_option autoImplicit false
open Matrix
open scoped ComplexConjugate InnerProductSpace Matrix
namespace Coelestis.ManyBody

universe u

/-- A quaternionic antiunitary structure has a complete orthonormal basis
whose consecutive pairs are `(v, J v)`. -/
theorem fermionic_antiunitary_paired_basis
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (J : E →ₗ⋆[ℂ] E) (hinner : ∀ x y, ⟪J x, J y⟫_ℂ = star ⟪x, y⟫_ℂ)
    (hsq : ∀ x, J (J x) = -x) :
    ∃ (k : ℕ) (w : OrthonormalBasis (Fin k × Fin 2) ℂ E),
      2 * k = Module.finrank ℂ E ∧
        ∀ i : Fin k, J (w (i, 0)) = w (i, 1) ∧ J (w (i, 1)) = -w (i, 0) := by
  sorry

/-- Every normalized skew-unitary block is entirely covered by canonical
pairs. Its full antiunitary coefficient matrix is block diagonal. -/
theorem fermionic_skew_unitary_paired_basis
    {ι : Type u} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : Aᴴ * A = 1) (hskew : Aᵀ = -A) :
    ∃ (k : ℕ) (w : OrthonormalBasis (Fin k × Fin 2) ℂ (EuclideanSpace ℂ ι)),
      2 * k = Fintype.card ι ∧
      ∀ (i j : Fin k) (a b : Fin 2),
        ⟪w (i, a), fermionicSkewConj A (w (j, b))⟫_ℂ =
          if i = j then (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) a b else 0 := by
  sorry

end Coelestis.ManyBody
