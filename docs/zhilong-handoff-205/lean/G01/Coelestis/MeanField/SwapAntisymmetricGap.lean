import Coelestis.MeanField.AufbauSwapGap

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
  have hentry : ∀ i k, (rankOne y - rankOne x) i k = star (y i) * y k - star (x i) * x k := by
    intro i k
    simp [rankOne, hx1, hy1, vecMulVec_apply]
  simp only [pairForm, hentry, dotProduct, mulVec, Fintype.sum_prod_type, Finset.mul_sum,
    Pi.star_apply, antisymmetricPair, star_sub, star_mul']
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  ring

/-- For orthonormal orbitals the antisymmetric pair has squared norm two. -/
theorem antisymmetricPair_norm {M : ℕ} {x y : Fin M → ℂ} (hx1 : star x ⬝ᵥ x = 1)
    (hy1 : star y ⬝ᵥ y = 1) (hxy : star x ⬝ᵥ y = 0) (hyx : star y ⬝ᵥ x = 0) :
    star (antisymmetricPair x y) ⬝ᵥ antisymmetricPair x y = 2 := by
  have hexpand : star (antisymmetricPair x y) ⬝ᵥ antisymmetricPair x y =
      (star x ⬝ᵥ x) * (star y ⬝ᵥ y) + (star y ⬝ᵥ y) * (star x ⬝ᵥ x) -
        (star x ⬝ᵥ y) * (star y ⬝ᵥ x) - (star y ⬝ᵥ x) * (star x ⬝ᵥ y) := by
    simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Pi.star_apply, antisymmetricPair, star_sub, star_mul']
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [hexpand, hx1, hy1, hxy, hyx]
  norm_num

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
  have hPt : (Pᵀ)ᴴ = Pᵀ := by
    ext i j
    simpa [conjTranspose_apply, transpose_apply] using congrFun (congrFun hPh j) i
  have hxy : star x ⬝ᵥ y = 0 := by
    calc star x ⬝ᵥ y = star (Pᵀ *ᵥ x) ⬝ᵥ y := by rw [hx]
      _ = star x ⬝ᵥ (Pᵀ *ᵥ y) := by rw [star_mulVec, hPt, dotProduct_mulVec]
      _ = 0 := by rw [hy, dotProduct_zero]
  have hyx : star y ⬝ᵥ x = 0 := by rw [star_dotProduct, hxy, star_zero]
  have hgap := hf_swap_gap hPh hPP hPtr hmin hx hy hx1 hy1
  dsimp only at hgap
  rw [pairForm_swap_eq V hx1 hy1] at hgap
  have hw := hV (antisymmetricPair x y) (fun i j => by simp only [antisymmetricPair]; ring)
  rw [antisymmetricPair_norm hx1 hy1 hxy hyx] at hw
  have hhalf : (-2⁻¹ : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; norm_num
  rw [hhalf, Complex.re_ofReal_mul] at hgap
  have h2 : (2 : ℂ).re = 2 := by norm_num
  rw [h2] at hw
  linarith

end Coelestis.MeanField
