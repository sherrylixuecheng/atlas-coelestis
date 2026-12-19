import CoelestisStatements.QuantumInformation.CKWMonogamy

/-!
# QI-28 supplement · Wootters concurrence of a pure two-qubit state

**Theory.** For a pure two-qubit state `ψ = Σ c_ij |ij⟩`, Wootters' concurrence of
`ρ = |ψ⟩⟨ψ|` is `C = 2 |c₀₀ c₁₁ − c₀₁ c₁₀|`. It equals the spin-flip overlap
`|⟨ψ*| σ_y ⊗ σ_y |ψ⟩|`, and it vanishes exactly when `ψ` is a product state `a ⊗ b`.

**Setting.** A two-qubit vector is `ψ : Fin 2 × Fin 2 → ℂ`, `ψ (i, j) = c_ij`. The concurrence of
a `4 × 4` matrix is QI-28's `ckwWoottersConcurrence` (Wootters' formula
`max(0, λ₁ − λ₂ − λ₃ − λ₄)` from the spectrum of `ρ ρ̃`), and the spin-flip operator is QI-28's
`ckwSpinFlipOp = σ_y ⊗ σ_y`. The pure-state density matrix is `ρ = ψ ψᴴ`
(`Matrix.vecMulVec ψ (star ψ)`).

**Assumptions.** None: the identities are homogeneous and hold for every vector, normalized or
not (for a unit vector `C ∈ [0, 1]`).

**Version.** Pure states only, with Wootters' mixed-state definition specialized to rank one.

**Proof sketch.** Write `ρ = V Vᴴ` with the `4 × 2` factor `V = (ψ | 0)` and apply QI-28.3:
`C² = Re tr(ρ ρ̃) − 2 |det τ|` with `τ = Vᵀ S V`. Here `τ` has the single nonzero entry
`τ₀₀ = ψᵀ S ψ = −2 (c₀₀ c₁₁ − c₀₁ c₁₀)`, so `det τ = 0` and `tr(ρ ρ̃) = |τ₀₀|²`. A `2 × 2`
coefficient matrix with zero determinant has rank at most one, which gives the product form.

**Not covered.** Mixed states (convex roof), the entanglement of formation as a function of `C`,
and the relation `C² = 2(1 − tr ρ_A²)` (proved in the vendored `TwoQubitMaximalMagic` library
in its own vector convention).

Catalogue parent QI-28 (extends QI-28.3). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open Matrix

noncomputable section

/-- The pure-state concurrence formula `2 |c₀₀ c₁₁ − c₀₁ c₁₀|`. -/
def pureConcurrence (ψ : Fin 2 × Fin 2 → ℂ) : ℝ :=
  2 * ‖ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0)‖

/-- The pure-state density matrix `|ψ⟩⟨ψ| = ψ ψᴴ`. -/
def pureDensity (ψ : Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.vecMulVec ψ (star ψ)

/-- A product state `a ⊗ b`: `ψ (i, j) = a i b j`. -/
def IsProductState (ψ : Fin 2 × Fin 2 → ℂ) : Prop :=
  ∃ a b : Fin 2 → ℂ, ∀ i j, ψ (i, j) = a i * b j

/-- **Spin-flip form.** `C = |⟨ψ*| σ_y ⊗ σ_y |ψ⟩| = |Σ_ij ψ_i (σ_y ⊗ σ_y)_ij ψ_j|`. -/
theorem pureConcurrence_eq_spinFlip (ψ : Fin 2 × Fin 2 → ℂ) :
    pureConcurrence ψ = ‖∑ i, ∑ j, ψ i * ckwSpinFlipOp i j * ψ j‖ := by
  sorry

/-- **Wootters' formula on a pure state.** The concurrence of `|ψ⟩⟨ψ|` defined from the spectrum of
`ρ ρ̃` (QI-28) equals `2 |c₀₀ c₁₁ − c₀₁ c₁₀|`. -/
theorem woottersConcurrence_pureDensity (ψ : Fin 2 × Fin 2 → ℂ) :
    ckwWoottersConcurrence (pureDensity ψ) = pureConcurrence ψ := by
  sorry

/-- **Separability criterion.** `C = 0` exactly for product states `ψ = a ⊗ b`. -/
theorem pureConcurrence_eq_zero_iff (ψ : Fin 2 × Fin 2 → ℂ) :
    pureConcurrence ψ = 0 ↔ IsProductState ψ := by
  sorry

end

end Coelestis.QuantumInformation
