import CoelestisStatements.ManyBody.FermionicSingularSectors
import CoelestisStatements.ManyBody.FermionicPairedBasis

/-!
# MB-19 · Canonical blocks of a fermionic pairing with diagonal normal part

Apply the sector separation theorem to the CAR. Restrict the Gram identity
to each normal singular-value fiber. The zero fiber has a unitary anomalous
block, the unit fiber has zero anomalous block, and each interior fiber has
an anomalous block with an orthonormal basis of two-dimensional pairs of size
√(1−p²). The conclusion covers all occupied fibers at once. The initial
left/right singular-value change of basis is outside the diagonal setting.
-/

set_option autoImplicit false
open Matrix WithLp
open scoped ComplexConjugate InnerProductSpace Matrix
namespace Coelestis.ManyBody

variable {ι : Type*} [Fintype ι] [DecidableEq ι]


/-- Diagonal normal CAR determine all anomalous singular-value blocks.
The off-diagonal fibers vanish, and interior fibers admit the complete
skew-pair form. -/
theorem fermionic_diagonal_canonical_sectors
    (p : ι → ℝ) (V : Matrix ι ι ℂ) (hp : ∀ i, 0 ≤ p i)
    (hNormal : Matrix.diagonal (fun i => (p i : ℂ)) *
      Matrix.diagonal (fun i => (p i : ℂ)) + V * Vᴴ = 1)
    (hPair : Matrix.diagonal (fun i => (p i : ℂ)) * Vᵀ +
      V * Matrix.diagonal (fun i => (p i : ℂ)) = 0) :
    (∀ i, p i ≤ 1) ∧ (∀ i j, p i ≠ p j → V i j = 0) ∧
    ∀ a : ℝ,
      let κ := {i : ι // p i = a}
      let B : Matrix κ κ ℂ := V.submatrix Subtype.val Subtype.val
      (a = 0 → Bᴴ * B = 1) ∧ (a = 1 → B = 0) ∧
      (0 < a → a < 1 →
        ∃ (k : ℕ) (w : OrthonormalBasis (Fin k × Fin 2) ℂ (EuclideanSpace ℂ κ)),
          ∀ (i j : Fin k) (s t : Fin 2),
            ⟪w (i, s), fermionicSkewConj B (w (j, t))⟫_ℂ =
              if i = j then (Real.sqrt (1 - a ^ 2) : ℂ) *
                (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) s t else 0) := by
  sorry

end Coelestis.ManyBody
