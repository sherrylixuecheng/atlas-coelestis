import Coelestis.CondensedMatter.BetheTwoMagnonNonvanishing

/-!
# Explicit finite-ring two-magnon Bethe eigenstates (CD-105)

The two nontrivial complex cube roots of unity are reciprocal and their
two-body scattering phases equal the respective roots. Hence they solve the
Bethe equations on periodic rings with length congruent to one modulo three.
The distinct-root nonvanishing result and the periodic sector eigen-equation
give a nonzero physical coefficient vector with shifted XXX energy `-3J`.
This family fixes the two roots explicitly and does not address completeness.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

/-- The reciprocal primitive cubic roots, with the positive-imaginary root first. -/
noncomputable def betheTwoMagnonCubicRoots : Fin 2 → ℂ :=
  ![⟨-1 / 2, Real.sqrt 3 / 2⟩, ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩]

/-- The periodic two-down-spin coefficient vector obtained from the cubic roots. -/
noncomputable def betheTwoMagnonCubicState (L : ℕ) : (Fin L → Bool) → ℂ :=
  xxxSectorState (betheBulkWave betheTwoMagnonCubicRoots
    (betheScatteringAmplitude betheTwoMagnonCubicRoots))

private theorem cubic_root_sum :
    betheTwoMagnonCubicRoots 0 + betheTwoMagnonCubicRoots 1 = -1 := by
  apply Complex.ext <;> norm_num [betheTwoMagnonCubicRoots]

private theorem cubic_root_product :
    betheTwoMagnonCubicRoots 0 * betheTwoMagnonCubicRoots 1 = 1 := by
  have hSqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [betheTwoMagnonCubicRoots, Complex.mul_re]
    nlinarith only [hSqrt]
  · simp [betheTwoMagnonCubicRoots, Complex.mul_im]
    ring

/-- The explicit reciprocal roots solve the regular periodic Bethe equations
when the ring length is one modulo three. -/
theorem bethe_two_magnon_cubic_roots_solve (L : ℕ) (hLength : L % 3 = 1) :
    (∀ j, betheTwoMagnonCubicRoots j ^ 3 = 1 ∧
      betheTwoMagnonCubicRoots j ≠ 0 ∧ betheTwoMagnonCubicRoots j ≠ 1) ∧
    betheTwoMagnonCubicRoots 0 ≠ betheTwoMagnonCubicRoots 1 ∧
    betheTwoMagnonCubicRoots 0 * betheTwoMagnonCubicRoots 1 = 1 ∧
    (∀ j k, j ≠ k → bethePairNumerator
      (betheTwoMagnonCubicRoots j) (betheTwoMagnonCubicRoots k) ≠ 0) ∧
    betheEquations L betheTwoMagnonCubicRoots := by
  let z := betheTwoMagnonCubicRoots
  have hSum : z 0 + z 1 = -1 := cubic_root_sum
  have hProd : z 0 * z 1 = 1 := cubic_root_product
  have hNZ (j : Fin 2) : z j ≠ 0 := by
    intro hz
    have hr := congrArg Complex.re hz
    fin_cases j <;> norm_num [z, betheTwoMagnonCubicRoots] at hr
  have hOne (j : Fin 2) : z j ≠ 1 := by
    intro hz
    have hr := congrArg Complex.re hz
    fin_cases j <;> norm_num [z, betheTwoMagnonCubicRoots] at hr
  have hDistinct : z 0 ≠ z 1 := by
    intro h
    have hi := congrArg Complex.im h
    norm_num [z, betheTwoMagnonCubicRoots] at hi
    have hSqrt : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hQuad (j : Fin 2) : z j ^ 2 + z j + 1 = 0 := by
    fin_cases j
    · change z 0 ^ 2 + z 0 + 1 = 0
      linear_combination z 0 * hSum - hProd
    · change z 1 ^ 2 + z 1 + 1 = 0
      linear_combination z 1 * hSum - hProd
  have hCube (j : Fin 2) : z j ^ 3 = 1 := by
    linear_combination (z j - 1) * hQuad j
  have hPow (j : Fin 2) : z j ^ L = z j := by
    have hForm : L = 3 * (L / 3) + 1 := by omega
    rw [hForm, pow_succ, pow_mul, hCube, one_pow, one_mul]
  have hNumerator (j k : Fin 2) (hjk : j ≠ k) :
      bethePairNumerator (z j) (z k) = 2 * (1 - z j) := by
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · change 1 + z 0 * z 1 - 2 * z 0 = 2 * (1 - z 0)
      linear_combination hProd
    · change 1 + z 1 * z 0 - 2 * z 1 = 2 * (1 - z 1)
      linear_combination hProd
    · exact absurd rfl hjk
  have hRegular (j k : Fin 2) (hjk : j ≠ k) : bethePairNumerator (z j) (z k) ≠ 0 := by
    rw [hNumerator j k hjk]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (hOne j).symm)
  refine ⟨fun j => ⟨hCube j, hNZ j, hOne j⟩, hDistinct, hProd, hRegular, ?_⟩
  apply (bethe_equations_mul_iff L z hRegular).mp
  have h₀ : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have h₁ : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  intro j
  fin_cases j
  · change z 0 ^ L * (∏ k ∈ Finset.univ.erase (0 : Fin 2), -bethePairNumerator (z k) (z 0)) =
      ∏ k ∈ Finset.univ.erase (0 : Fin 2), bethePairNumerator (z 0) (z k)
    rw [h₀, Finset.prod_singleton, Finset.prod_singleton, hPow]
    unfold bethePairNumerator
    linear_combination (1 - z 0) * hProd
  · change z 1 ^ L * (∏ k ∈ Finset.univ.erase (1 : Fin 2), -bethePairNumerator (z k) (z 1)) =
      ∏ k ∈ Finset.univ.erase (1 : Fin 2), bethePairNumerator (z 1) (z k)
    rw [h₁, Finset.prod_singleton, Finset.prod_singleton, hPow]
    unfold bethePairNumerator
    linear_combination (1 - z 1) * hProd

/-- An actual nonzero two-magnon eigenvector at shifted energy `-3J` on
periodic rings of length at least three and congruent to one modulo three. -/
theorem bethe_two_magnon_cubic_ring_eigenvector (L : ℕ) (hL : 3 ≤ L)
    (hLength : L % 3 = 1) (J : ℝ) :
    betheTwoMagnonCubicState L ≠ 0 ∧ ∀ s : Fin L → Bool,
      xxxPeriodicExchange (finRotate L) J (betheTwoMagnonCubicState L) s =
        (-3 * (J : ℂ)) * betheTwoMagnonCubicState L s := by
  obtain ⟨hRoots, hDistinct, hProd, hRegular, hBethe⟩ :=
    bethe_two_magnon_cubic_roots_solve L hLength
  let z := betheTwoMagnonCubicRoots
  have hE : (J : ℂ) / 2 * (∑ j, (z j + (z j)⁻¹ - 2)) = -3 * (J : ℂ) := by
    have hInv₀ : (z 0)⁻¹ = z 1 := inv_eq_of_mul_eq_one_right hProd
    have hInv₁ : (z 1)⁻¹ = z 0 := inv_eq_of_mul_eq_one_left hProd
    rw [Fin.sum_univ_two, hInv₀, hInv₁]
    have hSum : z 0 + z 1 = -1 := cubic_root_sum
    linear_combination (J : ℂ) * hSum
  refine ⟨bethe_two_magnon_state_ne_zero hL z hDistinct, fun s => ?_⟩
  have hEigen := bethe_ansatz_periodic_eigenvector_of_bethe_equations L J z
    (fun j => (hRoots j).2.1) hRegular hBethe s
  rw [hE] at hEigen
  exact hEigen

end Coelestis.CondensedMatter
