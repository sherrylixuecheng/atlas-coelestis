import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# QI-23 · Quantum teleportation of a qubit (statement)

**Theory.** Alice holds an unknown qubit `|ψ⟩` and shares the Bell pair `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2`
with Bob. Measuring her two qubits in the Bell basis `|β_{xz}⟩` gives one of four outcomes, each
with probability `1/4` whatever `|ψ⟩` is; she sends the two bits `(x, z)` to Bob, whose qubit is
then `X^x Z^z |ψ⟩`, and the Pauli correction `Z^z X^x` returns exactly `|ψ⟩`
(Bennett, Brassard, Crépeau, Jozsa, Peres, Wootters 1993).

**Setting and conventions.** A qubit is a vector `Fin 2 → ℂ` (components in the computational
basis `|0⟩, |1⟩`), normalized when `∑ i, ‖ψ i‖ ^ 2 = 1` (the norm of `EuclideanSpace ℂ (Fin 2)`).
`X = [[0, 1], [1, 0]]`, `Z = [[1, 0], [0, -1]]`; for an outcome bit `x : Fin 2` the power `X ^ x`
means `X ^ x.val`. Three-qubit vectors are functions on `(Fin 2 × Fin 2) × Fin 2`, ordered as
`((a, c), b)`: `a` is the input qubit, `c` is Alice's half of the Bell pair (both Alice's) and
`b` is Bob's qubit. The Bell basis is
`β_{xz}(a, c) = (1/√2) (-1)^{z a} [c = a + x]` (addition mod 2), so `β₀₀ = Φ⁺`, `β₀₁ = Φ⁻`,
`β₁₀ = Ψ⁺`, `β₁₁ = Ψ⁻`. The Bell measurement is the projective measurement onto
`|β_{xz}⟩⟨β_{xz}| ⊗ I`; Bob's unnormalized branch is `(⟨β_{xz}| ⊗ I) |ψ⟩|Φ⁺⟩`, the outcome
probability is its squared norm (Born rule) and the post-measurement state is the branch divided by
the square root of the probability. The resource is ideal: an exact shared `|Φ⁺⟩`, ideal Bell
measurement and noiseless classical channel.

**Results.** The decomposition `|ψ⟩|Φ⁺⟩ = ½ ∑_{x,z} |β_{xz}⟩ ⊗ X^x Z^z |ψ⟩` (QI-23.1, for every
`ψ`, not only normalized ones); orthonormality of the Bell basis (QI-23.2); Bob's branch equals
`½ X^x Z^z |ψ⟩` (QI-23.3); each outcome has probability `1/4` (QI-23.4); after the correction
`Z^z X^x` the normalized post-measurement state is exactly `|ψ⟩` (QI-23.5).

**Not covered here.** Qudit (and continuous-variable) teleportation, noisy or partially entangled
resources, imperfect measurements, teleportation fidelity bounds, and the no-signalling or
classical-communication lower bound (that two bits are necessary).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/QuantumInformation/QubitTeleportation.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id QI-23
(propositions QI-23.1–QI-23.5).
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

/-! ### Results -/

/-- **QI-23.1 · Teleportation identity.** For every qubit vector `ψ`,
`|ψ⟩|Φ⁺⟩ = ½ ∑_{x,z} |β_{xz}⟩ ⊗ X^x Z^z |ψ⟩`. -/
theorem teleportInput_eq_sum (ψ : Fin 2 → ℂ) :
    teleportInput ψ =
      (1 / 2 : ℂ) • ∑ x : Fin 2, ∑ z : Fin 2,
        aliceBobProduct (bellState x z) ((teleX ^ x.val * teleZ ^ z.val) *ᵥ ψ) := by
  sorry

/-- **QI-23.2 · The Bell basis is orthonormal:**
`⟨β_{xz}|β_{x'z'}⟩ = δ_{xx'} δ_{zz'}`. -/
theorem bellState_orthonormal (x z x' z' : Fin 2) :
    ∑ p : Fin 2 × Fin 2, conj (bellState x z p) * bellState x' z' p =
      if x = x' ∧ z = z' then 1 else 0 := by
  sorry

/-- **QI-23.3 · Bob's branch.** For the Bell outcome `(x, z)`, Bob's unnormalized branch is
`½ X^x Z^z |ψ⟩`. -/
theorem bobBranch_eq (ψ : Fin 2 → ℂ) (x z : Fin 2) :
    bobBranch ψ x z = (1 / 2 : ℂ) • ((teleX ^ x.val * teleZ ^ z.val) *ᵥ ψ) := by
  sorry

/-- **QI-23.4 · Uniform outcomes.** For a normalized input each of the four Bell outcomes has
probability `1/4`, independent of `ψ`. -/
theorem outcomeProb_eq (ψ : Fin 2 → ℂ) (hNorm : ∑ i, ‖ψ i‖ ^ 2 = 1) (x z : Fin 2) :
    outcomeProb ψ x z = 1 / 4 := by
  sorry

/-- **QI-23.5 · Teleportation.** For a normalized input and every Bell outcome `(x, z)`, Bob's
normalized post-measurement state is `X^x Z^z |ψ⟩`, and the Pauli correction `Z^z X^x` returns
exactly `|ψ⟩`. -/
theorem teleport_correction (ψ : Fin 2 → ℂ) (hNorm : ∑ i, ‖ψ i‖ ^ 2 = 1) (x z : Fin 2) :
    bobPostState ψ x z = (teleX ^ x.val * teleZ ^ z.val) *ᵥ ψ ∧
      (teleZ ^ z.val * teleX ^ x.val) *ᵥ bobPostState ψ x z = ψ := by
  sorry

end Coelestis.QuantumInformation
