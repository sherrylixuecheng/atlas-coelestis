import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import CoelestisStatements.ManyBody.FermionicDiagonalCanonicalSectors

/-!
# MB-19 · Fermionic pairing sectors from arbitrary CAR matrices

Apply QuantumInfo's square complex SVD to the normal block, including its
kernel. The anomalous block transforms by the conjugate of the right basis.
Transport both CAR identities and obtain all paired bases simultaneously.
The output uses the orthogonal direct sum indexed by singular values, not
a chosen global ordering of the pairs. On the zero fiber the anomalous
unitary may be absorbed by changing the left basis alone.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix InnerProductSpace
namespace Coelestis.ManyBody
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unitary left and right basis changes preserve both CAR equations when
the anomalous block uses the conjugated right basis. -/
theorem fermionic_rotate_car (U V : Matrix ι ι ℂ) (L R : Matrix.unitaryGroup ι ℂ)
    (hn : U * Uᴴ + V * Vᴴ = 1) (hp : U * Vᵀ + V * Uᵀ = 0) :
    let D := L.valᴴ * U * R.val
    let B := L.valᴴ * V * (R.valᴴ)ᵀ
    D * Dᴴ + B * Bᴴ = 1 ∧ D * Bᵀ + B * Dᵀ = 0 := by
  sorry

/-- Arbitrary finite CAR pair: two unitary basis changes, nonnegative normal
diagonal and canonical anomalous pairs in each interior singular fiber. -/
theorem fermionic_car_canonical_sectors (U V : Matrix ι ι ℂ)
    (hn : U * Uᴴ + V * Vᴴ = 1) (hp : U * Vᵀ + V * Uᵀ = 0) :
    ∃ (L R : Matrix.unitaryGroup ι ℂ) (p : ι → ℝ),
      L.valᴴ * U * R.val = Matrix.diagonal (fun i => (p i : ℂ)) ∧
      (∀ i, 0 ≤ p i) ∧
      let W := L.valᴴ * V * (R.valᴴ)ᵀ
      (∀ i, p i ≤ 1) ∧ (∀ i j, p i ≠ p j → W i j = 0) ∧
      ∀ a : ℝ,
        let κ := {i : ι // p i = a}
        let B : Matrix κ κ ℂ := W.submatrix Subtype.val Subtype.val
        (a = 0 → Bᴴ * B = 1) ∧ (a = 1 → B = 0) ∧
        (0 < a → a < 1 →
          ∃ (k : ℕ) (w : OrthonormalBasis (Fin k × Fin 2) ℂ (EuclideanSpace ℂ κ)),
            ∀ (i j : Fin k) (s t : Fin 2),
              ⟪w (i, s), fermionicSkewConj B (w (j, t))⟫_ℂ =
                if i = j then (Real.sqrt (1 - a ^ 2) : ℂ) *
                  (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) s t else 0) := by
  sorry

end Coelestis.ManyBody
