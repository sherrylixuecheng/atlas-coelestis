import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CoelestisStatements.QuantumInformation.PureStateConcurrence
import CoelestisStatements.QuantumInformation.SpectralVonNeumannEntropy

/-!
# Entanglement of a pure two-qubit state as a function of its concurrence

**Theory.** For a normalized pure two-qubit state `ψ` with Wootters concurrence `C`, the reduced
state `ρ_A = tr_B |ψ⟩⟨ψ|` has trace `1` and determinant `C² / 4`, so its two eigenvalues are
`(1 ± √(1 − C²)) / 2`. Its von Neumann entropy (the entanglement of formation of a pure state)
is therefore `S(ρ_A) = h((1 + √(1 − C²)) / 2)` with `h` the binary entropy, and this function of
`C` is strictly increasing on `[0, 1]`.

**Setting.** A two-qubit vector is `ψ : Fin 2 × Fin 2 → ℂ`, `ψ (i, j) = c_ij` (QI-133). The
concurrence is QI-133's `pureConcurrence ψ = 2 |c₀₀ c₁₁ − c₀₁ c₁₀|`, which equals QI-28's
`ckwWoottersConcurrence (pureDensity ψ)` (QI-133 `woottersConcurrence_pureDensity`). The reduced
state `pureReducedA ψ` is the partial trace over the second qubit of QI-133's
`pureDensity ψ = ψ ψᴴ`, entrywise `(ρ_A)_{ii'} = Σ_j (ψ ψᴴ)_{(i,j),(i',j)}`. The von Neumann
entropy is QI-01's `spectralVonNeumannEntropy`, `−Σ λ log λ` over
`Matrix.IsHermitian.eigenvalues` with `Real.negMulLog`. The binary entropy is Mathlib's
`Real.binEntropy`.

**Assumptions.** Normalization `hNorm : Σ_{ab} ‖ψ ab‖² = 1`, an explicit hypothesis wherever it is
used. The determinant identity `det ρ_A = C² / 4` holds for every vector.

**Version.** Pure states only. The entanglement of formation of a pure state is the entropy of
entanglement `S(ρ_A)`; here it is expressed through the concurrence.

**Proof sketch.** Expanding the `2 × 2` determinant gives
`det ρ_A = |c₀₀ c₁₁ − c₀₁ c₁₀|² = C² / 4` (a Lagrange-type identity). With `λ₀ + λ₁ = 1` and
`λ₀ λ₁ = C² / 4`, each eigenvalue satisfies `(2λ − 1)² = 1 − C²`, so `λ = (1 ± √(1 − C²)) / 2`
and `C ≤ 1`. The entropy is `negMulLog λ₀ + negMulLog (1 − λ₀) = h(λ₀)`, and `h` is symmetric
about `1/2`. Monotonicity: `C ↦ (1 + √(1 − C²)) / 2` is strictly decreasing from `[0, 1]` onto
`[1/2, 1]`, where `h` is strictly decreasing.

**Not covered.** The mixed-state entanglement of formation (convex roof over pure-state
decompositions) and Wootters' formula for it; the identification of `S(ρ_A)` with
`S(ρ_B)`; the inverse map from entropy to concurrence. Source to be checked.

Catalogue id: QI-138 (extension of QI-133). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open Matrix

noncomputable section

/-- The reduced state `ρ_A = tr_B |ψ⟩⟨ψ|` of a two-qubit vector, the partial trace over the
second qubit of QI-133's `pureDensity ψ`. -/
def pureReducedA (ψ : Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i i' => ∑ j, pureDensity ψ (i, j) (i', j)

/-- The pure-state entanglement of formation as a function of the concurrence:
`E(C) = h((1 + √(1 − C²)) / 2)`. -/
def pureEntanglementOfFormation (C : ℝ) : ℝ :=
  Real.binEntropy ((1 + Real.sqrt (1 - C ^ 2)) / 2)

/-- The reduced state is Hermitian. -/
theorem pureReducedA_isHermitian (ψ : Fin 2 × Fin 2 → ℂ) : (pureReducedA ψ).IsHermitian := by
  sorry

/-- A normalized state has a reduced state of unit trace. -/
theorem pureReducedA_trace (ψ : Fin 2 × Fin 2 → ℂ) (hNorm : ∑ ab, ‖ψ ab‖ ^ 2 = 1) :
    (pureReducedA ψ).trace = 1 := by
  sorry

/-- **Determinant of the reduced state.** `det ρ_A = |c₀₀ c₁₁ − c₀₁ c₁₀|² = C² / 4`, for every
vector. -/
theorem pureReducedA_det (ψ : Fin 2 × Fin 2 → ℂ) :
    (pureReducedA ψ).det = ((pureConcurrence ψ ^ 2 / 4 : ℝ) : ℂ) := by
  sorry

/-- **Eigenvalues of the reduced state.** For a normalized two-qubit vector with concurrence `C`,
each eigenvalue of `ρ_A` is `(1 + √(1 − C²)) / 2` or `(1 − √(1 − C²)) / 2`. -/
theorem pureReducedA_eigenvalues (ψ : Fin 2 × Fin 2 → ℂ) (hNorm : ∑ ab, ‖ψ ab‖ ^ 2 = 1)
    (i : Fin 2) :
    (pureReducedA_isHermitian ψ).eigenvalues i =
        (1 + Real.sqrt (1 - pureConcurrence ψ ^ 2)) / 2 ∨
      (pureReducedA_isHermitian ψ).eigenvalues i =
        (1 - Real.sqrt (1 - pureConcurrence ψ ^ 2)) / 2 := by
  sorry

/-- The concurrence of a normalized pure two-qubit state lies in `[0, 1]`. -/
theorem pureConcurrence_mem_Icc (ψ : Fin 2 × Fin 2 → ℂ) (hNorm : ∑ ab, ‖ψ ab‖ ^ 2 = 1) :
    pureConcurrence ψ ∈ Set.Icc (0 : ℝ) 1 := by
  sorry

/-- **Entropy of entanglement through the concurrence.** For a normalized pure two-qubit state,
`S(ρ_A) = h((1 + √(1 − C²)) / 2)`. -/
theorem pureReducedA_entropy (ψ : Fin 2 × Fin 2 → ℂ) (hNorm : ∑ ab, ‖ψ ab‖ ^ 2 = 1) :
    spectralVonNeumannEntropy (pureReducedA_isHermitian ψ) =
      pureEntanglementOfFormation (pureConcurrence ψ) := by
  sorry

/-- The same identity with QI-28's Wootters concurrence of `|ψ⟩⟨ψ|`. -/
theorem pureReducedA_entropy_wootters (ψ : Fin 2 × Fin 2 → ℂ)
    (hNorm : ∑ ab, ‖ψ ab‖ ^ 2 = 1) :
    spectralVonNeumannEntropy (pureReducedA_isHermitian ψ) =
      pureEntanglementOfFormation (ckwWoottersConcurrence (pureDensity ψ)) := by
  sorry

/-- **Monotonicity.** `E(C) = h((1 + √(1 − C²)) / 2)` is strictly increasing on `[0, 1]`. -/
theorem pureEntanglementOfFormation_strictMonoOn :
    StrictMonoOn pureEntanglementOfFormation (Set.Icc 0 1) := by
  sorry

/-- Non-strict form: `E` is monotone on `[0, 1]`. -/
theorem pureEntanglementOfFormation_monotoneOn :
    MonotoneOn pureEntanglementOfFormation (Set.Icc 0 1) := by
  sorry

end

end Coelestis.QuantumInformation
