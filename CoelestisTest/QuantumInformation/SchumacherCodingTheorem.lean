import Coelestis.QuantumInformation.SchumacherCodingTheorem

/-! # QI-29 · A pure one-symbol memoryless source -/

open Filter Matrix Topology
open scoped Matrix
namespace Coelestis.QuantumInformation

private theorem pure_entropy :
    schumacherEntropyBits (PMF.pure (0 : Fin 1)) = 0 := by
  simp [schumacherEntropyBits, iidSpectralEntropy, iidSpectralInfo, Fin.sum_univ_one,
    PMF.pure_apply]

example : schumacherEntropyBits (PMF.pure (0 : Fin 1)) = 0 := pure_entropy

example :
    ∃ s : ∀ n : ℕ, Finset (Fin n → Fin 1),
      ∃ C : ∀ n, SchumacherCode (Fin n → Fin 1) ↥(s n)
          (Unit ⊕ ↥((s n)ᶜ : Finset (Fin n → Fin 1))) Unit,
        (∀ᶠ n : ℕ in atTop, ((s n).card : ℝ) ≤ (2 : ℝ) ^ (n : ℝ)) ∧
        Tendsto (fun n => (C n).fidelity (schumacherBlockState (PMF.pure (0 : Fin 1)) 1))
          atTop (𝓝 1) := by
  have hp (i : Fin 1) : 0 < ((PMF.pure (0 : Fin 1)) i).toReal := by
    rw [Subsingleton.elim i 0]
    simp [PMF.pure_apply]
  simpa using schumacher_coding_achievable_limit (PMF.pure (0 : Fin 1)) hp
    (fun _ => 1) (fun _ => by simp) (fun _ => by simp) 1 (by rw [pure_entropy]; norm_num)

end Coelestis.QuantumInformation
