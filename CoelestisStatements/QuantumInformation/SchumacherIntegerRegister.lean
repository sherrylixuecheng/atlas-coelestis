import CoelestisStatements.QuantumInformation.SchumacherCodingTheorem

/-!
# QI-29 · Compression using whole qubits

A finite register is embedded into a register of bit strings. The encoder
lands in the embedded subspace. The decoder handles the unused states by a
trace-preserving replacement operation, with zero contribution to the
end-to-end fidelity. A strict rate slack absorbs the integer rounding.
-/

set_option autoImplicit false
open Filter Matrix Topology
open scoped Matrix
namespace Coelestis.QuantumInformation

variable {I J A B K η : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
  [Fintype K] [Fintype η] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq η]

/-- Embed a compressed register into q actual qubits while preserving
entanglement fidelity for every input density matrix. -/
theorem schumacher_embed_qubits (C : SchumacherCode I J A B) (j₀ : J) (q : ℕ)
    (hq : Fintype.card J ≤ 2 ^ q) :
    ∃ D : SchumacherCode I (Fin q → Bool) A ((Unit ⊕ Fin (2 ^ q - Fintype.card J)) × B),
      ∀ ρ, D.fidelity ρ = C.fidelity ρ := by
  sorry

/-- At every rate strictly above spectral entropy there is a sequence of
integer-qubit codes with fidelity tending to one, with q ≤ n R eventually. -/
theorem schumacher_integer_qubit_achievable {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι]
    (p : PMF ι) (hp : ∀ i, 0 < (p i).toReal)
    (U : ∀ n : ℕ, Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (hU : ∀ n, (U n)ᴴ * U n = 1) (hV : ∀ n, U n * (U n)ᴴ = 1)
    (R : ℝ) (hr : schumacherEntropyBits p < R) :
    ∃ (q : ℕ → ℕ) (s : ∀ n : ℕ, Finset (Fin n → ι)),
      ∃ C : ∀ n, SchumacherCode (Fin n → ι) (Fin (q n) → Bool)
          (Unit ⊕ ↥((s n)ᶜ : Finset (Fin n → ι)))
          ((Unit ⊕ Fin (2 ^ q n - (s n).card)) × Unit),
        (∀ᶠ n : ℕ in atTop, (q n : ℝ) ≤ (n : ℝ) * R) ∧
        Tendsto (fun n => (C n).fidelity (schumacherBlockState p (U n))) atTop (𝓝 1) := by
  sorry

/-- A sequence with a strict deficit in whole qubits per source symbol
obeys the same strong converse. -/
theorem schumacher_integer_qubit_converse {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι]
    (p : PMF ι) (hp : ∀ i, 0 < (p i).toReal)
    (U : ∀ n : ℕ, Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (hU : ∀ n, (U n)ᴴ * U n = 1) (hV : ∀ n, U n * (U n)ᴴ = 1)
    (R : ℝ) (hr : R < schumacherEntropyBits p)
    (q : ℕ → ℕ) {A B : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    (C : ∀ n, SchumacherCode (Fin n → ι) (Fin (q n) → Bool) (A n) (B n))
    (hsize : ∀ᶠ n : ℕ in atTop, (q n : ℝ) ≤ (n : ℝ) * R) :
    Tendsto (fun n => (C n).fidelity (schumacherBlockState p (U n))) atTop (𝓝 0) := by
  sorry

/-- Embed a block density matrix on its supported coordinates and put zero
on the orthogonal complement. -/
noncomputable def schumacherZeroExtend (ρ : Matrix I I ℂ) : Matrix (I ⊕ η) (I ⊕ η) ℂ :=
  (schumacherKeep (κ := I) (η := η))ᴴ * ρ * (schumacherKeep (κ := I) (η := η))

/-- With zero weight on the extra input coordinates, a code on the source
support extends to the full source space without any fidelity change. -/
theorem schumacher_extend_zero_source (C : SchumacherCode I J A B) (i₀ : I) :
    ∃ D : SchumacherCode (I ⊕ η) J ((Unit ⊕ η) × A) B,
      ∀ ρ, D.fidelity (schumacherZeroExtend ρ) = C.fidelity ρ := by
  sorry

/-- Restricting any code to the positive support before encoding and adding a
replacement branch after decoding can only increase its fidelity. Thus the
strong converse on the positive support also bounds arbitrary full-space
codes on a zero-extended state. -/
theorem schumacher_restrict_zero_source (C : SchumacherCode (I ⊕ η) J A B) (i₀ : I) :
    ∃ D : SchumacherCode I J A (B × (Unit ⊕ η)),
      ∀ ρ, C.fidelity (schumacherZeroExtend ρ) ≤ D.fidelity ρ := by
  sorry

/-- The normalized spectral distribution on the support retains exactly
the original positive masses. -/
noncomputable def schumacherSupportPMF {ι : Type*} (p : PMF ι) : PMF p.support :=
  ⟨fun i => p i, by
    apply CompleteLattice.summable.hasSum_iff.mpr
    exact (tsum_subtype_eq_of_support_subset (show Function.support p ⊆ p.support from le_rfl)).trans
      p.tsum_coe⟩

theorem schumacher_support_strictly_positive {ι : Type*} (p : PMF ι) (i : p.support) :
    0 < (schumacherSupportPMF p i).toReal := by
  sorry

/-- Deleting the zero modes does not change the entropy threshold. -/
theorem schumacher_support_entropy {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (p : PMF ι) [Fintype p.support] :
    schumacherEntropyBits (schumacherSupportPMF p) = schumacherEntropyBits p := by
  sorry

/-- Products of supported eigenvectors index precisely the supported
block eigenvectors. The other block coordinates carry zero weight. -/
noncomputable def schumacherSupportWords {ι : Type*} (p : PMF ι) (n : ℕ) :
    ((Fin n → p.support) ⊕ {x : Fin n → ι // ¬ ∀ j, x j ∈ p.support}) ≃ (Fin n → ι) := by
  classical
  exact (Equiv.sumCongr (Equiv.subtypePiEquivPi).symm (Equiv.refl _)).trans
    (Equiv.sumCompl fun x : Fin n → ι => ∀ j, x j ∈ p.support)

/-- Relabeling the full product source by supported words and discarded
words identifies it with the zero-extension of the supported source. -/
theorem schumacher_full_block_eq_zero_extend {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF ι) [Fintype p.support] [DecidableEq p.support] (n : ℕ)
    [Fintype {x : Fin n → ι // ¬ ∀ j, x j ∈ p.support}]
    [DecidableEq {x : Fin n → ι // ¬ ∀ j, x j ∈ p.support}] :
    (schumacherBlockState p (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ)).submatrix
      (schumacherSupportWords p n) (schumacherSupportWords p n) =
    schumacherZeroExtend (η := {x : Fin n → ι // ¬ ∀ j, x j ∈ p.support})
      (schumacherBlockState (schumacherSupportPMF p)
        (1 : Matrix (Fin n → p.support) (Fin n → p.support) ℂ)) := by
  sorry

/-- In the full split eigenbasis with any zero-weight sectors, whole-qubit
codes achieve the entropy rate of the supported distribution. -/
theorem schumacher_zero_extended_qubit_achievable {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι] {η : ℕ → Type*}
    [∀ n, Fintype (η n)] [∀ n, DecidableEq (η n)]
    (p : PMF ι) (hp : ∀ i, 0 < (p i).toReal)
    (R : ℝ) (hr : schumacherEntropyBits p < R) :
    ∃ (q : ℕ → ℕ) (s : ∀ n : ℕ, Finset (Fin n → ι)),
      ∃ C : ∀ n, SchumacherCode ((Fin n → ι) ⊕ η n) (Fin (q n) → Bool)
          ((Unit ⊕ η n) × (Unit ⊕ ↥((s n)ᶜ : Finset (Fin n → ι))))
          ((Unit ⊕ Fin (2 ^ q n - (s n).card)) × Unit),
        (∀ᶠ n : ℕ in atTop, (q n : ℝ) ≤ (n : ℝ) * R) ∧
        Tendsto (fun n => (C n).fidelity (schumacherZeroExtend
          (schumacherBlockState p (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ)))) atTop (𝓝 1) := by
  sorry

/-- Arbitrary codes on the full split eigenbasis obey the strong converse
below the entropy of the positive support even in the presence of zero
eigenvalues. -/
theorem schumacher_zero_extended_qubit_converse {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι] {η : ℕ → Type*}
    [∀ n, Fintype (η n)] [∀ n, DecidableEq (η n)]
    (p : PMF ι) (hp : ∀ i, 0 < (p i).toReal) (R : ℝ) (hr : R < schumacherEntropyBits p)
    (q : ℕ → ℕ) {A B : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    (C : ∀ n, SchumacherCode ((Fin n → ι) ⊕ η n) (Fin (q n) → Bool) (A n) (B n))
    (hsize : ∀ᶠ n : ℕ in atTop, (q n : ℝ) ≤ (n : ℝ) * R) :
    Tendsto (fun n => (C n).fidelity (schumacherZeroExtend
      (schumacherBlockState p (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ)))) atTop (𝓝 0) := by
  sorry

end Coelestis.QuantumInformation
