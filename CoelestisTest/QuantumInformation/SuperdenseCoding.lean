import Coelestis.QuantumInformation.SuperdenseCoding

/-!
# Tests for QI-24 · Superdense coding

1. **Non-vacuity.** The theorems carry no hypotheses; the tests check that the objects are not
   degenerate: `|Φ⁺⟩` is a unit vector, it is the Bell state `β₀₀`, and two different bit pairs
   give different (indeed orthogonal) transmitted states, so the encoding is injective.
2. **Known answers**:
   * `(0, 0)`: Alice does nothing, the state stays `|Φ⁺⟩`;
   * `(1, 0)`: `X ⊗ I` gives `Ψ⁺ = (|01⟩ + |10⟩)/√2`, entries `1/√2` at `|01⟩` and `|10⟩`;
   * `(1, 1)`: `XZ ⊗ I` gives `-Ψ⁻`, with `Ψ⁻ = (|01⟩ - |10⟩)/√2`;
   * Bob decodes `(1, 0)` with probability `1` and never mistakes it for `(0, 1)`;
   * `|⟨Φ⁺|Φ⁻⟩|² = 0` while `⟨Φ⁺|Φ⁺⟩ = 1`.
-/

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation Matrix

/-- `|Φ⁺⟩` is normalized. -/
example : superdenseInner superdensePhiPlus superdensePhiPlus = 1 := by
  have hEnc : superdenseEncode 0 0 = superdensePhiPlus := by
    rw [superdenseEncode]; simp [superdensePauli]
  rw [← hEnc, superdense_encode_orthonormal]; simp

/-- Known answer: with bits `(0, 0)` the transmitted state is `|Φ⁺⟩ = β₀₀`. -/
example : superdenseEncode 0 0 = superdensePhiPlus ∧ superdenseBell 0 0 = superdensePhiPlus := by
  refine ⟨by rw [superdenseEncode]; simp [superdensePauli], ?_⟩
  funext p; obtain ⟨a, b⟩ := p
  fin_cases a <;> fin_cases b <;> simp [superdenseBell, superdensePhiPlus]

/-- Known answer: `X ⊗ I` sends `|Φ⁺⟩` to `Ψ⁺ = (|01⟩ + |10⟩)/√2`. -/
example : superdenseEncode 1 0 (0, 1) = ((Real.sqrt 2)⁻¹ : ℝ) ∧
    superdenseEncode 1 0 (1, 0) = ((Real.sqrt 2)⁻¹ : ℝ) ∧
    superdenseEncode 1 0 (0, 0) = 0 ∧ superdenseEncode 1 0 (1, 1) = 0 := by
  rw [superdense_encode_eq_bell]
  simp [superdenseBell, superdenseAmp]

/-- Known answer: `XZ ⊗ I` sends `|Φ⁺⟩` to `-Ψ⁻`, with `Ψ⁻ = (|01⟩ - |10⟩)/√2`. -/
example : superdenseEncode 1 1 (0, 1) = -((Real.sqrt 2)⁻¹ : ℝ) ∧
    superdenseEncode 1 1 (1, 0) = ((Real.sqrt 2)⁻¹ : ℝ) := by
  rw [superdense_encode_eq_bell]
  simp [superdenseBell, superdenseAmp]

/-- Known answer: decoding `(1, 0)` succeeds with probability `1`, and the outcome `(0, 1)` has
probability `0`. -/
example : superdenseProb 1 0 1 0 = 1 ∧ superdenseProb 0 1 1 0 = 0 := by
  simp [superdense_decode_prob]

/-- Known answer: `Φ⁺ ⊥ Φ⁻`, `⟨Φ⁺|Φ⁺⟩ = 1`. -/
example : superdenseInner (superdenseBell 0 0) (superdenseBell 0 1) = 0 ∧
    superdenseInner (superdenseBell 0 0) (superdenseBell 0 0) = 1 := by
  simp [superdense_bell_orthonormal]

/-- Non-vacuity: distinct bit pairs give distinct transmitted states (the encoding is injective). -/
example (x z x' z' : Fin 2) (hNe : (x', z') ≠ (x, z)) :
    superdenseEncode x' z' ≠ superdenseEncode x z := by
  intro hEq
  have hOne := superdense_encode_orthonormal x z x z
  have hZero := superdense_encode_orthonormal x z x' z'
  rw [hEq, hOne] at hZero
  simp [hNe] at hZero

/-- Non-vacuity: the Bell orthonormal basis exists and its vectors are the Bell states. -/
example : ∃ b : OrthonormalBasis (Fin 2 × Fin 2) ℂ (EuclideanSpace ℂ (Fin 2 × Fin 2)),
    b (1, 1) = WithLp.toLp 2 (superdenseBell 1 1) := by
  obtain ⟨b, hb⟩ := superdense_bell_orthonormalBasis
  exact ⟨b, hb (1, 1)⟩

end Coelestis.QuantumInformation.Test
