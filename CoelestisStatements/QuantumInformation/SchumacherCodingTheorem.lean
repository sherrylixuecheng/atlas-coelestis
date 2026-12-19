import CoelestisStatements.QuantumInformation.SchumacherAchievableRate

/-!
# QI-29 · Schumacher coding and strong converse in qubit units

A finite memoryless source is represented on its positive spectral support,
with product eigenvalues. A unitary can express each block in another
orthonormal basis. Above the entropy, the retained spectral code is a
trace-preserving encoder and decoder and attains any fidelity target below
one in all sufficiently long blocks. Below entropy every sequence of finite
Kraus codes under the same dimension constraint has entanglement fidelity
tending to zero. Rate is the logarithm base two of the transmitted dimension
per source symbol.
-/

set_option autoImplicit false
open Filter Matrix Topology
open scoped Matrix
namespace Coelestis.QuantumInformation

/-- An encoder and decoder with a common finite transmitted alphabet. -/
structure SchumacherCode (I J A B : Type*) [Fintype I] [Fintype J]
    [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq J] where
  encode : A → Matrix J I ℂ
  decode : B → Matrix I J ℂ
  encode_complete : ∑ a, (encode a)ᴴ * encode a = 1
  decode_complete : ∑ b, (decode b)ᴴ * decode b = 1

variable {I J A B : Type*} [Fintype I] [Fintype J]
  [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq J]

/-- The trace formula for the entanglement fidelity of the decoded channel. -/
noncomputable def SchumacherCode.fidelity (C : SchumacherCode I J A B) (ρ : Matrix I I ℂ) :
    ℝ :=
  ∑ a, ∑ b, ‖Matrix.trace (ρ * (C.decode b * C.encode a))‖ ^ 2

/-- Put a code given in eigenbasis coordinates into the physical basis.
The columns of U express the eigenvectors in the physical basis. -/
noncomputable def SchumacherCode.changeBasis (C : SchumacherCode I J A B) (U : Matrix I I ℂ)
    (hU : Uᴴ * U = 1) (hV : U * Uᴴ = 1) : SchumacherCode I J A B where
  encode a := C.encode a * Uᴴ
  decode b := U * C.decode b
  encode_complete := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp_rw [show ∀ a, U * (C.encode a)ᴴ * (C.encode a * Uᴴ) =
      U * ((C.encode a)ᴴ * C.encode a) * Uᴴ from fun a => by simp [Matrix.mul_assoc]]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, C.encode_complete, Matrix.mul_one, hV]
  decode_complete := by
    simp only [Matrix.conjTranspose_mul]
    simp_rw [show ∀ b, (C.decode b)ᴴ * Uᴴ * (U * C.decode b) =
      (C.decode b)ᴴ * ((Uᴴ * U) * C.decode b) from fun b => by simp [Matrix.mul_assoc]]
    simpa [hU] using C.decode_complete

theorem schumacher_fidelity_change_basis (C : SchumacherCode I J A B)
    (ρ U : Matrix I I ℂ) (hU : Uᴴ * U = 1) (hV : U * Uᴴ = 1) :
    (C.changeBasis U hU hV).fidelity (U * ρ * Uᴴ) = C.fidelity ρ := by
  sorry

/-- The entropy of a finite positive spectrum measured in bits. -/
noncomputable def schumacherEntropyBits {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (p : PMF ι) : ℝ :=
  iidSpectralEntropy p / Real.log 2

/-- The block density matrix in an orthonormal basis. The product law
on positive eigenvalues is normalized by the one-letter PMF. -/
noncomputable def schumacherBlockState {ι : Type*} (p : PMF ι) {n : ℕ}
    [Fintype (Fin n → ι)] [DecidableEq (Fin n → ι)] (U : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  U * Matrix.diagonal (fun x => ((∏ j, (p (x j)).toReal : ℝ) : ℂ)) * Uᴴ

/-- A rate above spectral entropy in qubits per symbol yields genuine
trace-preserving Kraus codes at every sufficiently long block length.
The same block unitary is used in the input state, encoder and decoder. -/
theorem schumacher_coding_achievability {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι]
    (p : PMF ι) (hp : ∀ i, 0 < (p i).toReal)
    (U : ∀ n : ℕ, Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (hU : ∀ n, (U n)ᴴ * U n = 1) (hV : ∀ n, U n * (U n)ᴴ = 1)
    (R : ℝ) (hr : schumacherEntropyBits p < R) (f : ℝ) (hf : f < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Finset (Fin n → ι), s.Nonempty ∧
      (s.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) ∧
      ∃ C : SchumacherCode (Fin n → ι) ↥s (Unit ⊕ ↥(sᶜ : Finset (Fin n → ι))) Unit,
        f < C.fidelity (schumacherBlockState p (U n)) := by
  sorry

/-- There is a single sequence of codes whose fidelities tend to one.
At each block length maximize the retained mass over the finite set of
spectral subsets that fit the dimension budget. -/
theorem schumacher_coding_achievable_limit {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι]
    (p : PMF ι) (hp : ∀ i, 0 < (p i).toReal)
    (U : ∀ n : ℕ, Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (hU : ∀ n, (U n)ᴴ * U n = 1) (hV : ∀ n, U n * (U n)ᴴ = 1)
    (R : ℝ) (hr : schumacherEntropyBits p < R) :
    ∃ s : ∀ n : ℕ, Finset (Fin n → ι),
      ∃ C : ∀ n, SchumacherCode (Fin n → ι) ↥(s n)
          (Unit ⊕ ↥((s n)ᶜ : Finset (Fin n → ι))) Unit,
        (∀ᶠ n : ℕ in atTop, ((s n).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R)) ∧
        Tendsto (fun n => (C n).fidelity (schumacherBlockState p (U n))) atTop (𝓝 1) := by
  sorry

/-- A strict rate deficit forces entanglement fidelity to zero for arbitrary
finite Kraus codes on the same source, in any orthonormal basis. -/
theorem schumacher_coding_strong_converse {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι]
    (p : PMF ι) (hp : ∀ i, 0 < (p i).toReal)
    (U : ∀ n : ℕ, Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (hU : ∀ n, (U n)ᴴ * U n = 1) (hV : ∀ n, U n * (U n)ᴴ = 1)
    (R : ℝ) (hr : R < schumacherEntropyBits p)
    {J A B : ℕ → Type*} [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
    [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    (C : ∀ n, SchumacherCode (Fin n → ι) (J n) (A n) (B n))
    (hsize : ∀ᶠ n : ℕ in atTop, (Fintype.card (J n) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R)) :
    Tendsto (fun n => (C n).fidelity (schumacherBlockState p (U n))) atTop (𝓝 0) := by
  sorry

end Coelestis.QuantumInformation
