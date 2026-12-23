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

/-- A fair binary source, each symbol with probability `1/2`. -/
private noncomputable def fair2 : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => 2⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- Known answer: a fair binary source carries one bit per symbol. -/
private theorem fair_entropy : schumacherEntropyBits fair2 = 1 := by
  simp only [schumacherEntropyBits, iidSpectralEntropy, iidSpectralInfo]
  have hl : Real.log 2 ≠ 0 := by positivity
  rw [div_eq_one_iff_eq hl]
  simp [fair2, PMF.ofFintype_apply, ENNReal.toReal_inv, Real.log_inv]

/-- A non-degenerate source (entropy one bit): compression at rate `3/2` qubits per symbol
is achievable with fidelity tending to one. -/
example :
    ∃ s : ∀ n : ℕ, Finset (Fin n → Fin 2),
      ∃ C : ∀ n, SchumacherCode (Fin n → Fin 2) ↥(s n)
          (Unit ⊕ ↥((s n)ᶜ : Finset (Fin n → Fin 2))) Unit,
        (∀ᶠ n : ℕ in atTop, ((s n).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (3 / 2))) ∧
        Tendsto (fun n => (C n).fidelity (schumacherBlockState fair2 1))
          atTop (𝓝 1) := by
  have hp (i : Fin 2) : 0 < (fair2 i).toReal := by
    simp [fair2, PMF.ofFintype_apply]
  exact schumacher_coding_achievable_limit fair2 hp
    (fun _ => 1) (fun _ => by simp) (fun _ => by simp) (3 / 2) (by rw [fair_entropy]; norm_num)

end Coelestis.QuantumInformation
