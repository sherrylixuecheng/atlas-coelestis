import Coelestis.Embedding.LevelShiftLimit

/-!
# Tests for the level-shift limit (EM-15, extension of EM-09)

Two real orbitals. `F₁ = !![0, 1; 1, 0]` couples the environment orbital `0` to the active orbital
`1`, and `P₁ = !![1, 0; 0, 0]` projects onto the environment orbital. `P₁` does not commute with
`F₁`, so EM-09's commuting hypothesis fails and the limit theorem is the relevant one.

1. **The hypotheses can hold together**: `P₁` is Hermitian and idempotent, `e₁ = (0, 1)` is a
   nonzero vector in `ker P₁`, and `F₁ P₁ ≠ P₁ F₁`.
2. **Known answers**: `Re (v† F_μ v) = μ + 2 t` for `v = (1, t)`; the compression
   `(1 − P₁) F₁ (1 − P₁)` is the zero matrix, so `λ_K = 0`. The headline theorems then give
   `rayleighMin (F₁ + μ P₁) ≤ 0` and convergence to `0`. (The exact lowest eigenvalue is
   `(μ − √(μ² + 4)) / 2`, which tends to `0` from below.)
-/

namespace Coelestis.Embedding.LevelShiftLimitTest

open Matrix Filter Topology Coelestis.Embedding

/-- Fock matrix coupling the environment orbital `0` and the active orbital `1`. -/
private def F₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Projector onto the environment orbital `0`. -/
private def P₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- The active orbital. -/
private def e₁ : Fin 2 → ℝ := ![0, 1]

private theorem P₁_isHermitian : P₁.IsHermitian := by
  show P₁ᴴ = P₁
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P₁, conjTranspose_apply]

private theorem P₁_idem : P₁ * P₁ = P₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P₁]

private theorem e₁_ne_zero : e₁ ≠ 0 := by
  intro h
  have := congrFun h 1
  simp [e₁] at this

private theorem P₁_e₁ : P₁ *ᵥ e₁ = 0 := by
  ext i
  fin_cases i <;> simp [P₁, e₁, mulVec, dotProduct, Fin.sum_univ_two]

/-- The projector genuinely fails to commute with the Fock matrix. -/
private theorem F₁_P₁_not_commute : ¬ Commute F₁ P₁ := by
  intro h
  have := congrFun (congrFun h.eq 0) 1
  simp [F₁, P₁] at this

/-- Witness: all hypotheses of the headline theorems hold together, without commutation. -/
private theorem hypotheses_hold :
    P₁.IsHermitian ∧ P₁ * P₁ = P₁ ∧ (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ P₁ *ᵥ v = 0) ∧
      ¬ Commute F₁ P₁ :=
  ⟨P₁_isHermitian, P₁_idem, ⟨e₁, e₁_ne_zero, P₁_e₁⟩, F₁_P₁_not_commute⟩

/-- Known answer: `Re (v† (F₁ + μ P₁) v) = μ + 2 t` for `v = (1, t)`. -/
private theorem rayleighForm_shift_value (μ t : ℝ) :
    rayleighForm (projectionLevelShift F₁ P₁ μ) ![1, t] = μ + 2 * t := by
  simp [rayleighForm, projectionLevelShift, F₁, P₁, mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The complementary projector `1 − P₁` onto the active orbital. -/
private theorem one_sub_P₁ : 1 - P₁ = !![0, 0; 0, 1] := by
  rw [P₁, one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The compression `(1 − P₁) F₁ (1 − P₁)` vanishes. -/
private theorem compression_eq_zero : (1 - P₁) * F₁ * (1 - P₁) = 0 := by
  rw [one_sub_P₁, F₁, mul_fin_two, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Known answer: `λ_K = 0`. -/
private theorem compressedRayleighMin_eq_zero : compressedRayleighMin F₁ P₁ = 0 := by
  have : Nonempty {v : Fin 2 → ℝ // v ≠ 0 ∧ P₁ *ᵥ v = 0} := ⟨⟨e₁, e₁_ne_zero, P₁_e₁⟩⟩
  rw [compressedRayleighMin, compression_eq_zero]
  simp [rayleighForm]

/-- The upper bound applied: the lowest Rayleigh value of `F₁ + μ P₁` is at most `0`. -/
example (μ : ℝ) : rayleighMin (projectionLevelShift F₁ P₁ μ) ≤ 0 :=
  compressedRayleighMin_eq_zero ▸
    levelShift_rayleighMin_le_compressed F₁ P₁ P₁_isHermitian ⟨e₁, e₁_ne_zero, P₁_e₁⟩ μ

/-- The limit applied: the lowest Rayleigh value of `F₁ + μ P₁` tends to `0`. -/
example : Tendsto (fun μ : ℝ => rayleighMin (projectionLevelShift F₁ P₁ μ)) atTop (𝓝 0) :=
  compressedRayleighMin_eq_zero ▸
    levelShift_rayleighMin_tendsto F₁ P₁ P₁_isHermitian P₁_idem ⟨e₁, e₁_ne_zero, P₁_e₁⟩

end Coelestis.Embedding.LevelShiftLimitTest
