import Coelestis.QuantumFoundations.BornDegenerate

/-! # The zero observable has one Born outcome even in dimension two. -/
namespace CoelestisTest.QuantumFoundations

open Coelestis.QuantumFoundations QM.Finite

example (T : HermitianMat (Fin 2) ℂ) (ψ : Ket (Fin 2)) :
    (∑ a ∈ Finset.univ.image T.H.eigenvalues, bornOutcome T ψ a) = 1 :=
  (bornOutcome_sum T ψ).1

example (T : HermitianMat (Fin 2) ℂ) (ψ : Ket (Fin 2))
    (h : ∀ i, T.H.eigenvalues i = 0) : bornOutcome T ψ 0 = 1 := by
  have hLevels : Finset.univ.image T.H.eigenvalues = {0} := by
    ext a
    simp [h, eq_comm]
  simpa [hLevels] using (bornOutcome_sum T ψ).1

end CoelestisTest.QuantumFoundations
