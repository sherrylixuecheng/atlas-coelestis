import CoelestisStatements.MeanField.AufbauSwapGap

/-!
# MF-09 · A Hartree–Fock gap from a lower bound on antisymmetric pairs

For the exact determinant swap `Δ = |y⟩⟨y| - |x⟩⟨x|` the interaction term of the energy is minus
half the expectation of the two-body matrix in the antisymmetric pair vector
`w = x ⊗ y - y ⊗ x`. If the interaction is bounded below by `μ` on antisymmetric pair vectors, the
occupied–virtual gap of the Fock matrix of a global minimizer is at least `μ`. With `μ > 0` this
gives a strict gap. Positive semidefiniteness alone does not: an interaction acting only on
symmetric pairs can be nonzero and still leave the gap zero.

Proof idea: expand both quadratic forms entrywise; occupied and virtual orbitals are orthogonal,
so `‖w‖² = 2`; then apply `hf_swap_gap`.

Not covered: strict positivity of a particular integral set, and infinite-dimensional spaces.
Catalogue id MF-09.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.MeanField

open Matrix QM.ManyBody Finset

/-- The antisymmetric pair vector `x ⊗ y - y ⊗ x`. -/
def antisymmetricPair {M : ℕ} (x y : Fin M → ℂ) : Fin M × Fin M → ℂ :=
  fun p => x p.1 * y p.2 - y p.1 * x p.2

/-- The swap interaction is minus half the expectation in the antisymmetric pair. -/
theorem pairForm_swap_eq {M : ℕ} (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    {x y : Fin M → ℂ} (hx1 : star x ⬝ᵥ x = 1) (hy1 : star y ⬝ᵥ y = 1) :
    pairForm V (rankOne y - rankOne x) (rankOne y - rankOne x) =
      -2⁻¹ * (star (antisymmetricPair x y) ⬝ᵥ (V *ᵥ antisymmetricPair x y)) := by
  sorry

/-- For orthonormal orbitals the antisymmetric pair has squared norm two. -/
theorem antisymmetricPair_norm {M : ℕ} {x y : Fin M → ℂ} (hx1 : star x ⬝ᵥ x = 1)
    (hy1 : star y ⬝ᵥ y = 1) (hxy : star x ⬝ᵥ y = 0) (hyx : star y ⬝ᵥ x = 0) :
    star (antisymmetricPair x y) ⬝ᵥ antisymmetricPair x y = 2 := by
  sorry

/-- A lower bound `μ` of the interaction on antisymmetric pairs is a lower bound of the
occupied–virtual gap at a global Hartree–Fock minimizer. -/
theorem hf_gap_of_antisymmetric_bound {M N : ℕ} {h P : Matrix (Fin M) (Fin M) ℂ}
    {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}
    (hPh : Pᴴ = P) (hPP : P * P = P) (hPtr : P.trace = N)
    (hmin : ∀ Q : Matrix (Fin M) (Fin M) ℂ, Qᴴ = Q → Q * Q = Q → Q.trace = N →
      hfEnergy h V P ≤ hfEnergy h V Q)
    {x y : Fin M → ℂ} (hx : Pᵀ *ᵥ x = x) (hy : Pᵀ *ᵥ y = 0)
    (hx1 : star x ⬝ᵥ x = 1) (hy1 : star y ⬝ᵥ y = 1) {μ : ℝ}
    (hV : ∀ z : Fin M × Fin M → ℂ, (∀ i j, z (i, j) = -z (j, i)) →
      μ * (star z ⬝ᵥ z).re ≤ (star z ⬝ᵥ (V *ᵥ z)).re) :
    μ ≤ (star y ⬝ᵥ (fockMat h V P *ᵥ y)).re - (star x ⬝ᵥ (fockMat h V P *ᵥ x)).re := by
  sorry

end Coelestis.MeanField
