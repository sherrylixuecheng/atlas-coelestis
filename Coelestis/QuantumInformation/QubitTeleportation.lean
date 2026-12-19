import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# QI-23 · Quantum teleportation of a qubit (proof)

Proofs of the statements in `CoelestisStatements/QuantumInformation/QubitTeleportation.lean`, under
the same names. Catalogue id QI-23 (propositions QI-23.1–QI-23.5).

**Setting.** As in the statement file: qubits are `Fin 2 → ℂ`, three-qubit vectors are indexed by
`((a, c), b)` (input, Alice's half of `|Φ⁺⟩`, Bob), `β_{xz}(a, c) = (1/√2)(-1)^{z a}[c = a + x]`,
the Bell measurement is `|β_{xz}⟩⟨β_{xz}| ⊗ I`, and the resource is an ideal `|Φ⁺⟩`.

**Proof sketch.** The key computation `(X^x Z^z ψ)(b) = (-1)^{z (b + x)} ψ(b + x)`
(`teleport_pauli_mulVec`) is checked on the four cases of `(x, z)`. Then the coefficient of
`((a, c), b)` on the right of QI-23.1 is
`(1/(2√2)) ∑_z (-1)^{z(b + c)} ψ(a) [x = a + c] = (1/√2) ψ(a) [b = c]`, the left side; this and
the Bell-basis orthonormality and Bob's branch `½ X^x Z^z ψ` are finite case checks using
`(√2)² = 2`. The outcome probability is `¼ ∑_b ‖ψ(b + x)‖² = ¼`, reindexing by the translation
`b ↦ b + x`. Since `√(1/4) = 1/2`, the normalized post-measurement state is `X^x Z^z ψ`, and
`Z^z X^x X^x Z^z = 1` gives back `ψ`.

**Not covered.** Qudit teleportation, noisy or partially entangled resources and fidelity bounds.
-/

namespace Coelestis.QuantumInformation

open Matrix
open scoped ComplexConjugate

/-- Pauli `X = [[0, 1], [1, 0]]` (bit flip). -/
def teleX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli `Z = [[1, 0], [0, -1]]` (phase flip). -/
def teleZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The Bell state `|β_{xz}⟩` on Alice's two qubits `(a, c)`:
`β_{xz}(a, c) = (1/√2) (-1)^{z a} [c = a + x]`. -/
noncomputable def bellState (x z : Fin 2) (p : Fin 2 × Fin 2) : ℂ :=
  if p.2 = p.1 + x then (-1 : ℂ) ^ (z.val * p.1.val) / (Real.sqrt 2 : ℂ) else 0

/-- The shared resource `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2 = |β₀₀⟩`, on (Alice's half, Bob's qubit). -/
noncomputable def bellPhiPlus : Fin 2 × Fin 2 → ℂ := bellState 0 0

/-- The three-qubit input `|ψ⟩ ⊗ |Φ⁺⟩`, indexed by `((a, c), b)`. -/
noncomputable def teleportInput (ψ : Fin 2 → ℂ) : (Fin 2 × Fin 2) × Fin 2 → ℂ :=
  fun q => ψ q.1.1 * bellPhiPlus (q.1.2, q.2)

/-- The product vector `|u⟩ ⊗ |v⟩` of a two-qubit vector of Alice and a qubit vector of Bob. -/
def aliceBobProduct (u : Fin 2 × Fin 2 → ℂ) (v : Fin 2 → ℂ) : (Fin 2 × Fin 2) × Fin 2 → ℂ :=
  fun q => u q.1 * v q.2

/-- Bob's unnormalized branch for the Bell outcome `(x, z)`:
`(⟨β_{xz}| ⊗ I) |ψ⟩|Φ⁺⟩`, i.e. `b ↦ ∑_{a,c} conj (β_{xz}(a, c)) · Ψ((a, c), b)`. -/
noncomputable def bobBranch (ψ : Fin 2 → ℂ) (x z : Fin 2) : Fin 2 → ℂ :=
  fun b => ∑ p : Fin 2 × Fin 2, conj (bellState x z p) * teleportInput ψ (p, b)

/-- The Born-rule probability of the Bell outcome `(x, z)`: the squared norm of Bob's branch. -/
noncomputable def outcomeProb (ψ : Fin 2 → ℂ) (x z : Fin 2) : ℝ :=
  ∑ b, ‖bobBranch ψ x z b‖ ^ 2

/-- Bob's normalized post-measurement state for the outcome `(x, z)`:
the branch divided by `√(outcome probability)`. -/
noncomputable def bobPostState (ψ : Fin 2 → ℂ) (x z : Fin 2) : Fin 2 → ℂ :=
  ((Real.sqrt (outcomeProb ψ x z) : ℂ))⁻¹ • bobBranch ψ x z

/-! ### Auxiliary computations -/

/-- `(X^x Z^z ψ)(b) = (-1)^{z (b + x)} ψ(b + x)`. -/
private lemma teleport_pauli_mulVec (ψ : Fin 2 → ℂ) (x z : Fin 2) :
    (teleX ^ x.val * teleZ ^ z.val) *ᵥ ψ =
      fun b => (-1 : ℂ) ^ (z.val * (b + x).val) * ψ (b + x) := by
  funext b
  fin_cases x <;> fin_cases z <;> fin_cases b <;>
    simp [teleX, teleZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]

/-- `(√2)² = 2` in `ℂ`. -/
private lemma teleport_sqrt2_sq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-! ### Results -/

/-- **QI-23.1 · Teleportation identity.** For every qubit vector `ψ`,
`|ψ⟩|Φ⁺⟩ = ½ ∑_{x,z} |β_{xz}⟩ ⊗ X^x Z^z |ψ⟩`. -/
theorem teleportInput_eq_sum (ψ : Fin 2 → ℂ) :
    teleportInput ψ =
      (1 / 2 : ℂ) • ∑ x : Fin 2, ∑ z : Fin 2,
        aliceBobProduct (bellState x z) ((teleX ^ x.val * teleZ ^ z.val) *ᵥ ψ) := by
  simp only [teleport_pauli_mulVec]
  funext q
  obtain ⟨⟨a, c⟩, b⟩ := q
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
  fin_cases a <;> fin_cases c <;> fin_cases b <;>
    simp [teleportInput, bellPhiPlus, bellState, aliceBobProduct, Fin.sum_univ_two] <;>
    field_simp <;> ring_nf

/-- **QI-23.2 · The Bell basis is orthonormal:**
`⟨β_{xz}|β_{x'z'}⟩ = δ_{xx'} δ_{zz'}`. -/
theorem bellState_orthonormal (x z x' z' : Fin 2) :
    ∑ p : Fin 2 × Fin 2, conj (bellState x z p) * bellState x' z' p =
      if x = x' ∧ z = z' then 1 else 0 := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
  have hc : conj (Real.sqrt 2 : ℂ) = Real.sqrt 2 := Complex.conj_ofReal _
  fin_cases x <;> fin_cases z <;> fin_cases x' <;> fin_cases z' <;>
    simp [bellState, Fintype.sum_prod_type, Fin.sum_univ_two, hc] <;>
    field_simp <;> norm_num [teleport_sqrt2_sq]

/-- **QI-23.3 · Bob's branch.** For the Bell outcome `(x, z)`, Bob's unnormalized branch is
`½ X^x Z^z |ψ⟩`. -/
theorem bobBranch_eq (ψ : Fin 2 → ℂ) (x z : Fin 2) :
    bobBranch ψ x z = (1 / 2 : ℂ) • ((teleX ^ x.val * teleZ ^ z.val) *ᵥ ψ) := by
  rw [teleport_pauli_mulVec]
  funext b
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
  have hc : conj (Real.sqrt 2 : ℂ) = Real.sqrt 2 := Complex.conj_ofReal _
  fin_cases x <;> fin_cases z <;> fin_cases b <;>
    simp [bobBranch, teleportInput, bellPhiPlus, bellState, Fintype.sum_prod_type,
      Fin.sum_univ_two, hc] <;>
    field_simp <;> ring_nf <;> norm_num [teleport_sqrt2_sq]

/-- **QI-23.4 · Uniform outcomes.** For a normalized input each of the four Bell outcomes has
probability `1/4`, independent of `ψ`. -/
theorem outcomeProb_eq (ψ : Fin 2 → ℂ) (hNorm : ∑ i, ‖ψ i‖ ^ 2 = 1) (x z : Fin 2) :
    outcomeProb ψ x z = 1 / 4 := by
  unfold outcomeProb
  rw [bobBranch_eq, teleport_pauli_mulVec]
  have hperm : ∑ b : Fin 2, ‖ψ (b + x)‖ ^ 2 = 1 := by
    rw [← hNorm]; exact Equiv.sum_comp (Equiv.addRight x) (fun i => ‖ψ i‖ ^ 2)
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  simp_rw [mul_pow]
  rw [← Finset.mul_sum, hperm, mul_one]
  norm_num

/-- **QI-23.5 · Teleportation.** For a normalized input and every Bell outcome `(x, z)`, Bob's
normalized post-measurement state is `X^x Z^z |ψ⟩`, and the Pauli correction `Z^z X^x` returns
exactly `|ψ⟩`. -/
theorem teleport_correction (ψ : Fin 2 → ℂ) (hNorm : ∑ i, ‖ψ i‖ ^ 2 = 1) (x z : Fin 2) :
    bobPostState ψ x z = (teleX ^ x.val * teleZ ^ z.val) *ᵥ ψ ∧
      (teleZ ^ z.val * teleX ^ x.val) *ᵥ bobPostState ψ x z = ψ := by
  have hpost : bobPostState ψ x z = (teleX ^ x.val * teleZ ^ z.val) *ᵥ ψ := by
    unfold bobPostState
    rw [outcomeProb_eq ψ hNorm, bobBranch_eq, smul_smul]
    have hs : Real.sqrt (1 / 4) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs]; norm_num
  refine ⟨hpost, ?_⟩
  rw [hpost, Matrix.mulVec_mulVec]
  have hid : teleZ ^ z.val * teleX ^ x.val * (teleX ^ x.val * teleZ ^ z.val) = 1 := by
    fin_cases x <;> fin_cases z <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [teleX, teleZ, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hid, Matrix.one_mulVec]

end Coelestis.QuantumInformation
