import QuantumInfo.Entropy.VonNeumann

/-!
# QI-110 · Rank-deficient concavity on the diagonal sector

A classical distribution gives a diagonal density matrix, and its
von Neumann entropy equals Shannon entropy because the eigenvalue list
is a permutation of the diagonal. Shannon concavity then gives diagonal
quantum-state concavity without positive-eigenvalue assumptions.
-/

namespace Coelestis.QuantumInformation

open Matrix

/-- Diagonal density states have the Shannon entropy of the input distribution, including zero masses. -/
theorem von_neumann_entropy_of_classical {n : Type*} [Fintype n] [DecidableEq n]
    (p : ProbDistribution n) : Sᵥₙ (MState.ofClassical p) = Hₛ p := by
  let ρ := MState.ofClassical p
  obtain ⟨e, he⟩ := Matrix.IsHermitian.eigenvalues_eq_of_unitary_similarity_diagonal
    ρ.M.H (U := 1) (by simp) (f := fun i => (p i : ℝ)) (by simp [ρ, HermitianMat.diagonal])
  unfold Sᵥₙ Hₛ
  symm
  exact Fintype.sum_equiv e _ _ (fun i => by
    have hi := congrFun he i
    rw [Function.comp_apply] at hi
    congr 1
    apply Subtype.ext
    exact hi.symm)

/-- Diagonal mixtures obey entropy concavity even when some diagonal entries vanish. -/
theorem diagonal_entropy_concavity {n : Type*} [Fintype n] [DecidableEq n]
    (p q : ProbDistribution n) (t : Prob) :
    (t : ℝ) * Sᵥₙ (MState.ofClassical p) + ((1 - t : Prob) : ℝ) * Sᵥₙ (MState.ofClassical q)
      ≤ Sᵥₙ (MState.ofClassical (t[p ↔ q])) := by
  simp only [von_neumann_entropy_of_classical]
  exact Hₛ_concave p q t

end Coelestis.QuantumInformation
