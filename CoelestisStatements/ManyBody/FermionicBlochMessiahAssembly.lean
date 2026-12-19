import CoelestisStatements.ManyBody.FermionicCARCanonical

/-!
# MB-19 · Fermionic Bloch–Messiah decomposition by singular sectors

For a finite square CAR pair, an SVD supplies the two outer unitary
changes. One additional change of the left unitary absorbs the anomalous
zero-sector unitary without altering the normal diagonal. The resulting
anomalous block is identity on that sector, zero on the unit sector,
and a direct sum of canonical skew pairs in orthonormal coordinates
on each interior singular-value fiber.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix InnerProductSpace
namespace Coelestis.ManyBody

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two unitaries put an arbitrary finite CAR pair into orthogonal
singular sectors. The zero singular sector is exactly the identity
anomalous block, and every interior sector is covered by scalar multiples
of the displayed two-mode skew block. -/
theorem fermionic_bloch_messiah_assembly (U V : Matrix ι ι ℂ)
    (hn : U * Uᴴ + V * Vᴴ = 1) (hp : U * Vᵀ + V * Uᵀ = 0) :
    ∃ (L R : Matrix.unitaryGroup ι ℂ) (p : ι → ℝ),
      U = L.val * Matrix.diagonal (fun i => (p i : ℂ)) * R.valᴴ ∧
      (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
      let W := L.valᴴ * V * (R.valᴴ)ᵀ
      V = L.val * W * R.valᵀ ∧
      (∀ i j, p i ≠ p j → W i j = 0) ∧
      (∀ i j, p i = 0 → W i j = (1 : Matrix ι ι ℂ) i j) ∧
      ∀ a : ℝ,
        let κ := {i : ι // p i = a}
        let B : Matrix κ κ ℂ := W.submatrix Subtype.val Subtype.val
        (a = 1 → B = 0) ∧
        (0 < a → a < 1 →
          ∃ (k : ℕ) (w : OrthonormalBasis (Fin k × Fin 2) ℂ (EuclideanSpace ℂ κ)),
            ∀ (i j : Fin k) (s t : Fin 2),
              ⟪w (i, s), fermionicSkewConj B (w (j, t))⟫_ℂ =
                if i = j then (Real.sqrt (1 - a ^ 2) : ℂ) *
                  (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) s t else 0) := by
  sorry

end Coelestis.ManyBody
