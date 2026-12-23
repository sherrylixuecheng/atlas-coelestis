import Coelestis.Embedding.ProjectionEmbedding

/-!
# Tests for EM-09 · Projection-based embedding

Two orbitals (real coefficients): orbital `0` is an occupied environment orbital with energy `-2`,
orbital `1` an active orbital with energy `-1`. So `F = diag(-2, -1)` and `P = diag(1, 0)`.

1. **The hypotheses can hold together** (the statements are not vacuous): `F` is Hermitian, `P` is
   Hermitian and idempotent, and `F P = P F`; with `ε_occ = -1` and `μ = 2` the bound
   `μ > ε_occ − λ_min(F)` holds (every eigenvalue of `F` is `≥ -2`).
2. **Known answers**: `F_2 = diag(0, -1)`: the environment orbital is shifted from `-2` to exactly
   `-2 + 2 = 0` (EM-09.2), now above the active orbital; the active orbital keeps its energy `-1` and
   is an eigenvector of `(1 − P) F (1 − P)` (EM-09.4, EM-09.5); the block decomposition holds
   (EM-09.3).
-/

namespace Coelestis.Embedding.ProjectionTest

open Matrix Coelestis.Embedding

/-- Fock matrix: environment orbital at `-2`, active orbital at `-1`. -/
private noncomputable def F₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-2, -1]

/-- Projector onto the environment orbital `0`. -/
private noncomputable def P₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]

/-- The environment orbital `e₀` and the active orbital `e₁`. -/
private def e₀ : Fin 2 → ℝ := ![1, 0]
private def e₁ : Fin 2 → ℝ := ![0, 1]

private theorem F₀_isHermitian : F₀.IsHermitian := by
  simp [F₀, IsHermitian]

private theorem P₀_isHermitian : P₀.IsHermitian := by
  simp [P₀, IsHermitian]

private theorem P₀_idem : P₀ * P₀ = P₀ := by
  rw [P₀, diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp

private theorem F₀_P₀_comm : Commute F₀ P₀ := by
  show F₀ * P₀ = P₀ * F₀
  simp only [F₀, P₀, diagonal_mul_diagonal, mul_comm]

/-- Every eigenvalue of `F₀` is at least `-2`: an eigenvector is nonzero in some component `j`,
which forces the eigenvalue to equal the diagonal entry `![-2, -1] j`. -/
private theorem F₀_eigenvalue_ge (i : Fin 2) : -2 ≤ F₀_isHermitian.eigenvalues i := by
  set u : Fin 2 → ℝ := ⇑(F₀_isHermitian.eigenvectorBasis i)
  have hu : F₀ *ᵥ u = F₀_isHermitian.eigenvalues i • u := F₀_isHermitian.mulVec_eigenvectorBasis i
  have hne : u ≠ 0 := by
    intro h0
    have := (F₀_isHermitian.eigenvectorBasis).orthonormal.ne_zero i
    apply this
    ext j
    exact congrFun h0 j
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := Function.ne_iff.mp hne
  have hcomp := congrFun hu j
  simp only [F₀, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hcomp
  have hval : ![(-2 : ℝ), -1] j = F₀_isHermitian.eigenvalues i := mul_right_cancel₀ hj hcomp
  fin_cases j <;> simp at hval <;> linarith

private theorem F₀_bound : (-1 : ℝ) - ⨅ i, F₀_isHermitian.eigenvalues i < 2 := by
  have : (-2 : ℝ) ≤ ⨅ i, F₀_isHermitian.eigenvalues i := le_ciInf F₀_eigenvalue_ge
  linarith

/-- Test 1: the hypotheses of EM-09.5 are satisfiable together. -/
example : ∃ (F P : Matrix (Fin 2) (Fin 2) ℝ) (hF : F.IsHermitian), P.IsHermitian ∧ P * P = P ∧
    Commute F P ∧ (-1 : ℝ) - ⨅ i, hF.eigenvalues i < 2 :=
  ⟨F₀, P₀, F₀_isHermitian, P₀_isHermitian, P₀_idem, F₀_P₀_comm, F₀_bound⟩

/-- Test 2a: the level-shifted operator is `diag(0, -1)`. -/
private theorem shift_eq : projectionLevelShift F₀ P₀ 2 = diagonal ![0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projectionLevelShift, F₀, P₀]

private theorem e₀_env : P₀ *ᵥ e₀ = e₀ := by
  ext i; fin_cases i <;> simp [P₀, e₀, mulVec_diagonal]

private theorem e₁_active : P₀ *ᵥ e₁ = 0 := by
  ext i; fin_cases i <;> simp [P₀, e₁, mulVec_diagonal]

private theorem F₀_e₀ : F₀ *ᵥ e₀ = ((-2 : ℝ) : ℝ) • e₀ := by
  ext i; fin_cases i <;> simp [F₀, e₀, mulVec_diagonal]

private theorem F₀_e₁ : F₀ *ᵥ e₁ = ((-1 : ℝ) : ℝ) • e₁ := by
  ext i; fin_cases i <;> simp [F₀, e₁, mulVec_diagonal]

/-- Test 2b (EM-09.1): `F_2 e₀` stays in the environment space. -/
example : P₀ *ᵥ (projectionLevelShift F₀ P₀ 2 *ᵥ e₀) = projectionLevelShift F₀ P₀ 2 *ᵥ e₀ :=
  levelShift_env_invariant F₀ P₀ P₀_idem F₀_P₀_comm 2 e₀ e₀_env

/-- Test 2c (EM-09.2): the environment orbital energy `-2` is shifted to exactly `0`. -/
example : projectionLevelShift F₀ P₀ 2 *ᵥ e₀ = ((-2 + 2 : ℝ) : ℝ) • e₀ :=
  (levelShift_env_eigen F₀ P₀ 2 (-2) e₀ e₀_env).mpr F₀_e₀

/-- Test 2c, by direct computation: `F_2 e₀ = 0 · e₀`. -/
example : projectionLevelShift F₀ P₀ 2 *ᵥ e₀ = (0 : ℝ) • e₀ := by
  rw [shift_eq]; ext i; fin_cases i <;> simp [e₀, mulVec_diagonal]

/-- Test 2d (EM-09.3): block decomposition. -/
example : projectionLevelShift F₀ P₀ 2 =
    (1 - P₀) * F₀ * (1 - P₀) + P₀ * (F₀ + ((2 : ℝ) : ℝ) • 1) * P₀ :=
  levelShift_block_decomposition F₀ P₀ P₀_idem F₀_P₀_comm 2

/-- Test 2e (EM-09.4): the active orbital is an eigenvector of `(1 − P) F (1 − P)` at `-1`. -/
private theorem active_e₁ : ((1 - P₀) * F₀ * (1 - P₀)) *ᵥ e₁ = ((-1 : ℝ) : ℝ) • e₁ :=
  (levelShift_active_eigen F₀ P₀ F₀_P₀_comm 2 (-1) e₁ e₁_active).mp
    (by rw [shift_eq]; ext i; fin_cases i <;> simp [e₁, mulVec_diagonal])

/-- Test 2f (EM-09.5): at `λ = ε_occ = -1` the eigenvector `e₁` of `F_2` is recovered from the
active-space problem. -/
example : projectionLevelShift F₀ P₀ 2 *ᵥ e₁ = ((-1 : ℝ) : ℝ) • e₁ :=
  (levelShift_low_orbitals_active F₀ P₀ F₀_isHermitian P₀_idem F₀_P₀_comm (-1) 2 F₀_bound (-1)
    le_rfl e₁).mpr ⟨e₁_active, active_e₁⟩

/-- Test 2g (EM-09.5): no eigenvector of `F_2` at energy `≤ -1` has an environment component; in
particular the environment orbital `e₀` is not one at `λ = -1`. -/
example : projectionLevelShift F₀ P₀ 2 *ᵥ e₀ ≠ ((-1 : ℝ) : ℝ) • e₀ := by
  intro h
  have := ((levelShift_low_orbitals_active F₀ P₀ F₀_isHermitian P₀_idem F₀_P₀_comm (-1) 2 F₀_bound
    (-1) le_rfl e₀).mp h).1
  rw [e₀_env] at this
  have h0 := congrFun this 0
  simp [e₀] at h0

end Coelestis.Embedding.ProjectionTest
