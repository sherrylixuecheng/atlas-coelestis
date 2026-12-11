import Mathlib

/-!
# EM-02 · DMET bath dimension (statement)

For an idempotent Hermitian one-particle density matrix `P` on fragment `A` and environment `E`, the
number of eigenvalues of `P_EE` that are neither 0 nor 1 (the bath orbitals) is at most `|A|`.

Statement only; the proof is `Coelestis/Embedding/BathDimension.lean` under the same name.
-/

namespace Coelestis.Embedding

open Matrix Unitary

theorem bath_dimension_le_fragment {𝕜 : Type*} [RCLike 𝕜] {A E : Type*} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E] (P : Matrix (A ⊕ E) (A ⊕ E) 𝕜) (hP : P.IsHermitian) (hidem : P * P = P) : Nat.card {i : E // (hP.submatrix Sum.inr).eigenvalues i ≠ 0 ∧ (hP.submatrix Sum.inr).eigenvalues i ≠ 1} ≤ Fintype.card A := by
  sorry

end Coelestis.Embedding
