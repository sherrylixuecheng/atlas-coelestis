import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# QI-28 · Coffman–Kundu–Wootters monogamy for pure three-qubit states (statement)

**Theory.** For a pure state of three qubits A, B, C, the squared Wootters concurrences of the
two-qubit marginals obey `C²(ρ_AB) + C²(ρ_AC) ≤ 4 det ρ_A`. The right-hand side is the tangle of
the cut A|BC. The deficit is the residual three-tangle `τ_ABC = 4 |Det ψ|`, where `Det` is
Cayley's hyperdeterminant written as `d₁ − 2d₂ + 4d₃` in the amplitudes.

**Setting.** A three-qubit vector is a function `ψ : Fin 2 × Fin 2 × Fin 2 → ℂ`, with
`ψ (a, b, c)` the amplitude of `|abc⟩`. The marginals are the partial traces of `|ψ⟩⟨ψ|`:
`ρ_AB = V Vᴴ`, where `V ((a,b), c) = ψ (a,b,c)`, so that
`ρ_AB ((a,b),(a',b')) = ∑_c ψ(a,b,c) conj ψ(a',b',c)`. Likewise
`ρ_AC = W Wᴴ` with `W ((a,c), b) = ψ (a,b,c)`, and `ρ_A = M Mᴴ` with `M (a,(b,c)) = ψ (a,b,c)`.

**Wootters concurrence.** It is defined for every 4 × 4 complex matrix ρ on `ℂ² ⊗ ℂ²`, not only
for these marginals. The spin flip is `ρ̃ = (σ_y ⊗ σ_y) ρ* (σ_y ⊗ σ_y)`, where `ρ*` is the
entrywise complex conjugate. Let `λ₁ ≥ … ≥ λ₄` be the square roots of the eigenvalues of `ρ ρ̃`,
counted with algebraic multiplicity as the roots of its characteristic polynomial. Then
`C(ρ) = max(0, λ₁ − λ₂ − λ₃ − λ₄)`. This is Wootters' formula written as
`max(0, 2 λ_max − ∑ λᵢ)`, which avoids sorting. For a density matrix the eigenvalues of `ρ ρ̃`
are real and non-negative. The definition takes `√(max(Re z, 0))` of each root `z`, so the real
part and truncation only matter outside that case. They do not matter for the marginals here:
the proof shows that the roots for `ρ_AB` are `0, 0, e₀, e₁` with `eᵢ ≥ 0`.

**Assumptions.** None beyond the setting. Both sides are homogeneous of degree four in `ψ`, so
the identities and the inequality hold for every vector. For a unit vector, `4 det ρ_A` is the
A|BC tangle `2(1 − tr ρ_A²)`. Unit vectors are used in the tests.

**Statements.**
* `ckw_trace_identity`: `tr(ρ_AB ρ̃_AB) + tr(ρ_AC ρ̃_AC) = 4 det ρ_A`.
* `ckw_concurrence_sq_AB`, `ckw_concurrence_sq_AC`: `C²(ρ_AB) = Re tr(ρ_AB ρ̃_AB) − 2 |Det ψ|`,
  and the same for AC.
* `ckw_residual_tangle`: `4 Re det ρ_A − C²(ρ_AB) − C²(ρ_AC) = 4 |Det ψ|`.
* `ckw_monogamy`: `C²(ρ_AB) + C²(ρ_AC) ≤ 4 Re det ρ_A`.

**Proof sketch.** Let `S = σ_y ⊗ σ_y` and `τ = Vᵀ S V`, a 2 × 2 complex symmetric matrix.
Then `ρ_AB ρ̃_AB = V (Vᴴ S V̄ Vᵀ S)`. The rectangular rule `charpoly_mul_comm'` gives
`charpoly(ρ_AB ρ̃_AB) = X² · charpoly(τᴴ τ)`. Thus the λ's are `0, 0, √e₀, √e₁`, where `eᵢ ≥ 0`
are the eigenvalues of the positive semidefinite matrix `τᴴ τ`. Hence `C = |√e₀ − √e₁|` and
`C² = (e₀ + e₁) − 2 √(e₀ e₁) = tr(τᴴ τ) − 2 |det τ|`. Also `tr(ρ_AB ρ̃_AB) = tr(τᴴ τ)` by
cyclicity, and `det τ_AB = det τ_AC = −Det ψ` as polynomials. The trace identity is a
polynomial identity in the amplitudes and their conjugates.

**Not covered.** Mixed three-qubit states, whose tangles are defined by convex roofs; the
n-qubit extension (Osborne–Verstraete); and the general fact that `ρ ρ̃` has a real
non-negative spectrum for every density matrix.

Reference: Coffman, Kundu, Wootters, Phys. Rev. A 61, 052306 (2000) (`coffman2000distributed`).
-/

namespace Coelestis.QuantumInformation

open Matrix
open scoped Kronecker NNReal

noncomputable section

/-- The Pauli matrix `σ_y = [[0, −i], [i, 0]]`. -/
def ckwPauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- The two-qubit spin-flip operator `σ_y ⊗ σ_y` on `ℂ² ⊗ ℂ²`, with basis `(a, b)`. -/
def ckwSpinFlipOp : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ckwPauliY ⊗ₖ ckwPauliY

/-- Wootters' spin-flipped matrix `ρ̃ = (σ_y ⊗ σ_y) ρ* (σ_y ⊗ σ_y)`, where `ρ*` is the
entrywise complex conjugate. -/
def ckwSpinFlip (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ckwSpinFlipOp * ρ.map (starRingEnd ℂ) * ckwSpinFlipOp

/-- The four Wootters numbers `λᵢ`: the square roots of the eigenvalues of `ρ ρ̃`, counted with
algebraic multiplicity (the roots of the characteristic polynomial over `ℂ`). Each root `z`
contributes `√(max(Re z, 0))`. -/
def ckwWoottersLambdas (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Multiset ℝ≥0 :=
  (ρ * ckwSpinFlip ρ).charpoly.roots.map fun z => NNReal.sqrt (Real.toNNReal z.re)

/-- Wootters concurrence `C(ρ) = max(0, λ₁ − λ₂ − λ₃ − λ₄)`, where `λ₁` is the largest Wootters
number. It is written as `max(0, 2 λ_max − ∑ λᵢ)`. -/
def ckwWoottersConcurrence (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℝ :=
  max 0 (2 * ((ckwWoottersLambdas ρ).sup : ℝ) - ((ckwWoottersLambdas ρ).sum : ℝ))

/-- The amplitudes arranged as a `(AB) × C` matrix: `V ((a, b), c) = ψ (a, b, c)`. -/
def ckwVecAB (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun ab c => ψ (ab.1, ab.2, c)

/-- The amplitudes arranged as an `(AC) × B` matrix: `W ((a, c), b) = ψ (a, b, c)`. -/
def ckwVecAC (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun ac b => ψ (ac.1, b, ac.2)

/-- The amplitudes arranged as an `A × (BC)` matrix: `M (a, (b, c)) = ψ (a, b, c)`. -/
def ckwVecA (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a bc => ψ (a, bc.1, bc.2)

/-- The marginal `ρ_AB = Tr_C |ψ⟩⟨ψ|`, with entries `∑_c ψ(a,b,c) conj ψ(a',b',c)`. -/
def ckwRhoAB (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ckwVecAB ψ * (ckwVecAB ψ)ᴴ

/-- The marginal `ρ_AC = Tr_B |ψ⟩⟨ψ|`, with entries `∑_b ψ(a,b,c) conj ψ(a',b,c')`. -/
def ckwRhoAC (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ckwVecAC ψ * (ckwVecAC ψ)ᴴ

/-- The marginal `ρ_A = Tr_BC |ψ⟩⟨ψ|`, with entries `∑_{b,c} ψ(a,b,c) conj ψ(a',b,c)`. -/
def ckwRhoA (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ckwVecA ψ * (ckwVecA ψ)ᴴ

/-- The A|BC tangle `4 det ρ_A`. `det ρ_A` is real, and its real part is taken. -/
def ckwTangleA (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) : ℝ :=
  4 * (ckwRhoA ψ).det.re

/-- Cayley's hyperdeterminant of the `2 × 2 × 2` amplitude array, in the form
`d₁ − 2 d₂ + 4 d₃` used by Coffman, Kundu and Wootters. The residual three-tangle is
`4 |Det ψ|`. -/
def ckwHyperdet (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) : ℂ :=
  (ψ (0, 0, 0) ^ 2 * ψ (1, 1, 1) ^ 2 + ψ (0, 0, 1) ^ 2 * ψ (1, 1, 0) ^ 2
      + ψ (0, 1, 0) ^ 2 * ψ (1, 0, 1) ^ 2 + ψ (1, 0, 0) ^ 2 * ψ (0, 1, 1) ^ 2)
    - 2 * (ψ (0, 0, 0) * ψ (1, 1, 1) * ψ (0, 1, 1) * ψ (1, 0, 0)
      + ψ (0, 0, 0) * ψ (1, 1, 1) * ψ (1, 0, 1) * ψ (0, 1, 0)
      + ψ (0, 0, 0) * ψ (1, 1, 1) * ψ (1, 1, 0) * ψ (0, 0, 1)
      + ψ (0, 1, 1) * ψ (1, 0, 0) * ψ (1, 0, 1) * ψ (0, 1, 0)
      + ψ (0, 1, 1) * ψ (1, 0, 0) * ψ (1, 1, 0) * ψ (0, 0, 1)
      + ψ (1, 0, 1) * ψ (0, 1, 0) * ψ (1, 1, 0) * ψ (0, 0, 1))
    + 4 * (ψ (0, 0, 0) * ψ (1, 1, 0) * ψ (1, 0, 1) * ψ (0, 1, 1)
      + ψ (1, 1, 1) * ψ (0, 0, 1) * ψ (0, 1, 0) * ψ (1, 0, 0))

/-- The antisymmetric symbol `ε = [[0, 1], [−1, 0]]`, with `σ_y = −i ε`. -/
def ckwEps : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- Scientific result · QI-28.3. -/
theorem ckw_concurrence_sq_of_factor (V : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ) :
    ckwWoottersConcurrence (V * Vᴴ) ^ 2
      = (V * Vᴴ * ckwSpinFlip (V * Vᴴ)).trace.re
          - 2 * ‖(Vᵀ * ckwSpinFlipOp * V).det‖ := by
  sorry

/-- **CKW trace identity.** `tr(ρ_AB ρ̃_AB) + tr(ρ_AC ρ̃_AC) = 4 det ρ_A` for every three-qubit
vector. -/
theorem ckw_trace_identity (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) :
    (ckwRhoAB ψ * ckwSpinFlip (ckwRhoAB ψ)).trace
        + (ckwRhoAC ψ * ckwSpinFlip (ckwRhoAC ψ)).trace = 4 * (ckwRhoA ψ).det := by
  sorry

/-- The squared Wootters concurrence of `ρ_AB` for a pure three-qubit state:
`C²(ρ_AB) = Re tr(ρ_AB ρ̃_AB) − 2 |Det ψ|`. -/
theorem ckw_concurrence_sq_AB (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) :
    ckwWoottersConcurrence (ckwRhoAB ψ) ^ 2
      = (ckwRhoAB ψ * ckwSpinFlip (ckwRhoAB ψ)).trace.re - 2 * ‖ckwHyperdet ψ‖ := by
  sorry

/-- The squared Wootters concurrence of `ρ_AC` for a pure three-qubit state:
`C²(ρ_AC) = Re tr(ρ_AC ρ̃_AC) − 2 |Det ψ|`. -/
theorem ckw_concurrence_sq_AC (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) :
    ckwWoottersConcurrence (ckwRhoAC ψ) ^ 2
      = (ckwRhoAC ψ * ckwSpinFlip (ckwRhoAC ψ)).trace.re - 2 * ‖ckwHyperdet ψ‖ := by
  sorry

/-- **Residual three-tangle.** `4 det ρ_A − C²(ρ_AB) − C²(ρ_AC) = 4 |Det ψ|`. -/
theorem ckw_residual_tangle (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) :
    ckwTangleA ψ - ckwWoottersConcurrence (ckwRhoAB ψ) ^ 2
        - ckwWoottersConcurrence (ckwRhoAC ψ) ^ 2 = 4 * ‖ckwHyperdet ψ‖ := by
  sorry

/-- **Coffman–Kundu–Wootters monogamy.** For a pure three-qubit state,
`C²(ρ_AB) + C²(ρ_AC) ≤ 4 det ρ_A`. -/
theorem ckw_monogamy (ψ : Fin 2 × Fin 2 × Fin 2 → ℂ) :
    ckwWoottersConcurrence (ckwRhoAB ψ) ^ 2 + ckwWoottersConcurrence (ckwRhoAC ψ) ^ 2
      ≤ ckwTangleA ψ := by
  sorry

end

end Coelestis.QuantumInformation
