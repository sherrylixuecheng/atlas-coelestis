import Coelestis.QuantumInformation.CKWMonogamy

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

/-- The `4 × 2` factor `(ψ | 0)` with `ψ ψᴴ = V Vᴴ`. -/
private def pureFactor (ψ : Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun ab c => if c = 0 then ψ ab else 0

private lemma pureFactor_mul (ψ : Fin 2 × Fin 2 → ℂ) :
    pureFactor ψ * (pureFactor ψ)ᴴ = pureDensity ψ := by
  ext x y
  simp [pureFactor, pureDensity, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.conjTranspose_apply]

private lemma pureTau (ψ : Fin 2 × Fin 2 → ℂ) (c c' : Fin 2) :
    ((pureFactor ψ)ᵀ * ckwSpinFlipOp * pureFactor ψ) c c' =
      if c = 0 ∧ c' = 0 then -2 * (ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0)) else 0 := by
  rw [ckwTau_apply]
  fin_cases c <;> fin_cases c' <;> simp [pureFactor]
  ring

/-- **Spin-flip form.** `C = |⟨ψ*| σ_y ⊗ σ_y |ψ⟩| = |Σ_ij ψ_i (σ_y ⊗ σ_y)_ij ψ_j|`. -/
theorem pureConcurrence_eq_spinFlip (ψ : Fin 2 × Fin 2 → ℂ) :
    pureConcurrence ψ = ‖∑ i, ∑ j, ψ i * ckwSpinFlipOp i j * ψ j‖ := by
  have h : ∑ i, ∑ j, ψ i * ckwSpinFlipOp i j * ψ j =
      -2 * (ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0)) := by
    have := pureTau ψ 0 0
    rw [ckwTau_apply] at this
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ckwSpinFlipOp_apply]
    simp [ckwEps]
    ring
  rw [h, norm_mul, norm_neg, pureConcurrence]
  norm_num

/-- **Wootters' formula on a pure state.** The concurrence of `|ψ⟩⟨ψ|` defined from the spectrum of
`ρ ρ̃` (QI-28) equals `2 |c₀₀ c₁₁ − c₀₁ c₁₀|`. -/
theorem woottersConcurrence_pureDensity (ψ : Fin 2 × Fin 2 → ℂ) :
    ckwWoottersConcurrence (pureDensity ψ) = pureConcurrence ψ := by
  set D := ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0)
  have hsq := ckw_concurrence_sq_of_factor (pureFactor ψ)
  rw [ckw_trace_spinFlip_eq, ckw_trace_conjTranspose_mul_self, Matrix.det_fin_two,
    pureTau, pureTau, pureTau, pureTau, pureFactor_mul] at hsq
  simp only [and_self, one_ne_zero, and_false, false_and, ite_true, ite_false, star_zero,
    mul_zero, add_zero, sub_zero, norm_zero] at hsq
  have hre : (star (-2 * D) * (-2 * D)).re = (2 * ‖D‖) ^ 2 := by
    rw [show star (-2 * D) * (-2 * D) = ((Complex.normSq (-2 * D) : ℝ) : ℂ) by
      rw [Complex.normSq_eq_conj_mul_self]; rfl]
    rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_mul, norm_neg]
    norm_num
  rw [hre] at hsq
  have hC : 0 ≤ ckwWoottersConcurrence (pureDensity ψ) := le_max_left _ _
  rw [pureConcurrence]
  nlinarith [norm_nonneg D, sq_nonneg (ckwWoottersConcurrence (pureDensity ψ) - 2 * ‖D‖),
    sq_nonneg (ckwWoottersConcurrence (pureDensity ψ) + 2 * ‖D‖)]

/-- **Separability criterion.** `C = 0` exactly for product states `ψ = a ⊗ b`. -/
theorem pureConcurrence_eq_zero_iff (ψ : Fin 2 × Fin 2 → ℂ) :
    pureConcurrence ψ = 0 ↔ IsProductState ψ := by
  rw [pureConcurrence, mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0), norm_eq_zero,
    sub_eq_zero]
  constructor
  · intro hD
    by_cases h00 : ψ (0, 0) = 0
    · by_cases h01 : ψ (0, 1) = 0
      · refine ⟨![0, 1], ![ψ (1, 0), ψ (1, 1)], fun i j => ?_⟩
        fin_cases i <;> fin_cases j <;> simp [h00, h01]
      · have h10 : ψ (1, 0) = 0 := by
          rw [h00, zero_mul] at hD
          exact (mul_eq_zero.mp hD.symm).resolve_left h01
        refine ⟨![1, ψ (1, 1) / ψ (0, 1)], ![0, ψ (0, 1)], fun i j => ?_⟩
        fin_cases i <;> fin_cases j <;> simp [h00, h10]
        field_simp
    · refine ⟨![1, ψ (1, 0) / ψ (0, 0)], ![ψ (0, 0), ψ (0, 1)], fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp
      · field_simp
      · field_simp; linear_combination hD
  · rintro ⟨a, b, hab⟩
    rw [hab, hab, hab, hab]; ring

end

end Coelestis.QuantumInformation
