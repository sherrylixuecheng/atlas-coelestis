import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# QI-24 · Superdense coding (statement)

**Theory.** Alice and Bob share the Bell pair `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2`. To send two classical
bits `(x, z)`, Alice applies `X^x Z^z` to her qubit and sends it to Bob (Bennett–Wiesner). The four
resulting states `(X^x Z^z ⊗ I)|Φ⁺⟩` are, up to the sign `(-1)^{xz}`, the four Bell states
`|β_{xz}⟩ = (|0 x⟩ + (-1)^z |1 x̄⟩)/√2`, which form an orthonormal basis of `ℂ² ⊗ ℂ² ≅ ℂ⁴`.
A measurement of both qubits in the Bell basis therefore returns `(x, z)` with probability one:
one transmitted qubit carries two classical bits.

**Setting and conventions.** Two qubits, ideal noiseless shared state `|Φ⁺⟩`, ideal Pauli gates and
ideal projective Bell measurement. Vectors on `ℂ² ⊗ ℂ²` are functions `Fin 2 × Fin 2 → ℂ`, with the
first component Alice's (transmitted) qubit and the second Bob's: `|ab⟩ = |a⟩_A ⊗ |b⟩_B`, and
`P ⊗ I` is the Kronecker product `P ⊗ₖ 1` acting by `mulVec`. Computational basis `|0⟩, |1⟩`
indexed by `Fin 2`; `X = [[0,1],[1,0]]`, `Y = [[0,-i],[i,0]]`, `Z = [[1,0],[0,-1]]`.
Alice's encoding of `(x, z)` is `X^x Z^z` (so `XZ = -iY` for `(1, 1)`; using `iY` or `Y` instead only
changes the global phase). The Bell basis is labelled so that decoding is the identity map on the
bits: `β₀₀ = Φ⁺`, `β₀₁ = Φ⁻`, `β₁₀ = Ψ⁺`, `β₁₁ = Ψ⁻`. Inner product `⟨u|v⟩ = ∑ conj(u p) v p`;
the Born probability of outcome `(x', z')` is `|⟨β_{x'z'}|ψ⟩|²`.

**Not covered here.** Optimality (no more than two bits per qubit even with entanglement, via the
Holevo bound, QI-09); noisy or partially entangled resources and the dense-coding capacity;
higher-dimensional (qudit) dense coding; the general POVM formalism (the Bell measurement is given
by its orthonormal basis and its rank-one projectors summing to the identity).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/QuantumInformation/SuperdenseCoding.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id QI-24
(propositions QI-24.1–QI-24.8).
-/

namespace Coelestis.QuantumInformation

open Matrix Complex
open scoped Kronecker ComplexConjugate

/-- Pauli matrix `X = σ_x = [[0, 1], [1, 0]]` in the computational basis `|0⟩, |1⟩` (`Fin 2`). -/
def sdPauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli matrix `Y = σ_y = [[0, -i], [i, 0]]`. -/
def sdPauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]

/-- Pauli matrix `Z = σ_z = [[1, 0], [0, -1]]`. -/
def sdPauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Alice's encoding operation for the two classical bits `(x, z)`: `X^x Z^z`
(so `(0,0) ↦ I`, `(0,1) ↦ Z`, `(1,0) ↦ X`, `(1,1) ↦ XZ = -iY`). -/
def superdensePauli (x z : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  sdPauliX ^ (x : ℕ) * sdPauliZ ^ (z : ℕ)

/-- The amplitude `1/√2`. -/
noncomputable def superdenseAmp : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

/-- The shared Bell state `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2` as a vector on `Fin 2 × Fin 2`; the first
component is Alice's qubit, the second Bob's (`|ab⟩ = |a⟩_A ⊗ |b⟩_B`). -/
noncomputable def superdensePhiPlus : Fin 2 × Fin 2 → ℂ :=
  fun p => if p.1 = p.2 then superdenseAmp else 0

/-- The Bell basis `|β_{xz}⟩ = (|0 x⟩ + (-1)^z |1 x̄⟩)/√2`, where `x̄ = 1 - x`:
`β₀₀ = Φ⁺`, `β₀₁ = Φ⁻`, `β₁₀ = Ψ⁺`, `β₁₁ = Ψ⁻`. -/
noncomputable def superdenseBell (x z : Fin 2) : Fin 2 × Fin 2 → ℂ := fun p =>
  if p.1 = 0 then (if p.2 = x then superdenseAmp else 0)
  else (if p.2 = x then 0 else (-1) ^ (z : ℕ) * superdenseAmp)

/-- The encoded two-qubit state `(X^x Z^z ⊗ I) |Φ⁺⟩` after Alice acts on her half. -/
noncomputable def superdenseEncode (x z : Fin 2) : Fin 2 × Fin 2 → ℂ :=
  (superdensePauli x z ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ superdensePhiPlus

/-- The inner product `⟨u|v⟩ = ∑ conj (u p) * v p` on `ℂ² ⊗ ℂ²` (conjugate-linear in `u`). -/
def superdenseInner (u v : Fin 2 × Fin 2 → ℂ) : ℂ := star u ⬝ᵥ v

/-- Born probability that Bob's Bell measurement returns `(x', z')` when Alice encoded `(x, z)`:
`|⟨β_{x'z'}| (X^x Z^z ⊗ I) |Φ⁺⟩|²`. -/
noncomputable def superdenseProb (x' z' x z : Fin 2) : ℝ :=
  Complex.normSq (superdenseInner (superdenseBell x' z') (superdenseEncode x z))

/-- QI-24.1 · Encoding produces a Bell state: `(X^x Z^z ⊗ I)|Φ⁺⟩ = (-1)^{xz} |β_{xz}⟩`. -/
theorem superdense_encode_eq_bell (x z : Fin 2) :
    superdenseEncode x z = ((-1) ^ ((x : ℕ) * (z : ℕ)) : ℂ) • superdenseBell x z := by
  sorry

/-- QI-24.2 · The four Bell states are orthonormal: `⟨β_{x'z'}|β_{xz}⟩ = δ_{(x',z'),(x,z)}`. -/
theorem superdense_bell_orthonormal (x z x' z' : Fin 2) :
    superdenseInner (superdenseBell x' z') (superdenseBell x z) =
      if (x', z') = (x, z) then 1 else 0 := by
  sorry

/-- QI-24.3 · The four encoded states `(X^x Z^z ⊗ I)|Φ⁺⟩` are orthonormal. -/
theorem superdense_encode_orthonormal (x z x' z' : Fin 2) :
    superdenseInner (superdenseEncode x' z') (superdenseEncode x z) =
      if (x', z') = (x, z) then 1 else 0 := by
  sorry

/-- QI-24.4 · The Bell states form an orthonormal basis of `ℂ⁴ = EuclideanSpace ℂ (Fin 2 × Fin 2)`,
indexed by the two bits `(x, z)`. -/
theorem superdense_bell_orthonormalBasis :
    ∃ b : OrthonormalBasis (Fin 2 × Fin 2) ℂ (EuclideanSpace ℂ (Fin 2 × Fin 2)),
      ∀ k, b k = WithLp.toLp 2 (superdenseBell k.1 k.2) := by
  sorry

/-- QI-24.5 · Completeness of the Bell measurement: the four rank-one projectors
`|β_{xz}⟩⟨β_{xz}|` sum to the identity on `ℂ² ⊗ ℂ²`. -/
theorem superdense_bell_completeness :
    ∑ k : Fin 2 × Fin 2, vecMulVec (superdenseBell k.1 k.2) (star (superdenseBell k.1 k.2)) =
      1 := by
  sorry

/-- QI-24.6 · Perfect decoding: the Bell measurement returns Alice's bits with probability one,
`|⟨β_{x'z'}|(X^x Z^z ⊗ I)|Φ⁺⟩|² = δ_{(x',z'),(x,z)}`. -/
theorem superdense_decode_prob (x' z' x z : Fin 2) :
    superdenseProb x' z' x z = if (x', z') = (x, z) then 1 else 0 := by
  sorry

/-- QI-24.7 · Alice's encoding is a local unitary on her qubit: `X^x Z^z ⊗ I` is unitary. -/
theorem superdense_local_unitary (x z : Fin 2) :
    superdensePauli x z ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  sorry

/-- QI-24.8 · Convention: the fourth encoding operation is `X Z = -i Y`. -/
theorem superdensePauli_one_one : superdensePauli 1 1 = -I • sdPauliY := by
  sorry

end Coelestis.QuantumInformation
