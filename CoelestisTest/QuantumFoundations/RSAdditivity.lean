import Coelestis.QuantumFoundations.RSAdditivity

/-!
# Tests for QM-30 · RS additivity for non-interacting subsystems

1. **The hypotheses can hold together**: two two-level systems with energies `(0, 2)` and
   `(0, 3)` give composite energies `0, 3, 2, 5`, so the composite reference level `(0, 0)` is
   simple; the factor and composite equations all have solutions, and the perturbations are
   Hermitian.
2. **Known answers** for the definitions: `pairEnergy` at `(1, 1)` is `2 + 3 = 5`; the first-order
   product ansatz is `ψ_A⁽⁰⁾ ⊗ ψ_B⁽¹⁾ + ψ_A⁽¹⁾ ⊗ ψ_B⁽⁰⁾`; the diagonal entry of
   `V_A ⊗ 1 + 1 ⊗ V_B` at `(0, 0)` is `V_A₀₀ + V_B₀₀ = 1 + 2 = 3`, which is the first-order
   composite energy `E⁽¹⁾ = 3`.
-/

namespace Coelestis.QuantumFoundations.Test.RSAdditivity

open Matrix FQChem.StatePrep.PerturbationTheory
open scoped Kronecker

/-- Unperturbed energies of `A`: `0, 2`. -/
private def eA₂ : Fin 2 → ℝ := ![0, 2]

/-- Unperturbed energies of `B`: `0, 3`. -/
private def eB₂ : Fin 2 → ℝ := ![0, 3]

/-- A real symmetric perturbation of `A`. -/
private def VA₂ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, 3]

/-- A real symmetric perturbation of `B`. -/
private def VB₂ : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; 1, 0]

private theorem pair_nondegenerate :
    Nondegenerate (pairEnergy eA₂ eB₂) ((0 : Fin 2), (0 : Fin 2)) := by
  rintro ⟨i, j⟩ hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  all_goals norm_num [pairEnergy, eA₂, eB₂]

private theorem VA₂_hermitian : VA₂.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [VA₂, conjTranspose_apply]

private theorem VB₂_hermitian : VB₂.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [VB₂, conjTranspose_apply]

private theorem eA₂_nondegenerate : Nondegenerate eA₂ 0 := by
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · simp [eA₂]

private theorem eB₂_nondegenerate : Nondegenerate eB₂ 0 := by
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · simp [eB₂]

/-- Test 1: all hypotheses of `rsEquations_pair_unique` hold together, with Hermitian
perturbations. -/
example : ∃ (ψA : ℕ → Fin 2 → ℂ) (EA : ℕ → ℂ) (ψB : ℕ → Fin 2 → ℂ) (EB : ℕ → ℂ)
    (ψ : ℕ → Fin 2 × Fin 2 → ℂ) (E : ℕ → ℂ),
    Nondegenerate (pairEnergy eA₂ eB₂) ((0 : Fin 2), (0 : Fin 2)) ∧
      RSEquations eA₂ VA₂ 0 ψA EA ∧ RSEquations eB₂ VB₂ 0 ψB EB ∧
      RSEquations (pairEnergy eA₂ eB₂) (pairPerturbation VA₂ VB₂) (0, 0) ψ E ∧
      (pairPerturbation VA₂ VB₂).IsHermitian :=
  ⟨_, _, _, _, _, _, pair_nondegenerate,
    rsEquations_rsState eA₂ VA₂ 0 eA₂_nondegenerate,
    rsEquations_rsState eB₂ VB₂ 0 eB₂_nondegenerate,
    rsEquations_rsState _ _ _ pair_nondegenerate,
    pairPerturbation_isHermitian VA₂ VB₂ VA₂_hermitian VB₂_hermitian⟩

/-- Test 1b: on this instance the headline gives `E⁽ⁿ⁾ = E_A⁽ⁿ⁾ + E_B⁽ⁿ⁾` at every order. -/
example (n : ℕ) :
    rsEnergy (pairEnergy eA₂ eB₂) (pairPerturbation VA₂ VB₂) ((0 : Fin 2), (0 : Fin 2)) n =
      rsEnergy eA₂ VA₂ 0 n + rsEnergy eB₂ VB₂ 0 n :=
  congrFun (rsState_pair eA₂ VA₂ 0 eB₂ VB₂ 0 pair_nondegenerate).2 n

/-- Test 2a: `pairEnergy eA₂ eB₂ (1, 1) = 2 + 3 = 5`. -/
example : pairEnergy eA₂ eB₂ ((1 : Fin 2), (1 : Fin 2)) = 5 := by
  norm_num [pairEnergy, eA₂, eB₂]

/-- Test 2b: the first-order product ansatz is `ψ_A⁽⁰⁾ ⊗ ψ_B⁽¹⁾ + ψ_A⁽¹⁾ ⊗ ψ_B⁽⁰⁾`. -/
example (ψA ψB : ℕ → Fin 2 → ℂ) (i j : Fin 2) :
    productState ψA ψB 1 (i, j) = ψA 0 i * ψB 1 j + ψA 1 i * ψB 0 j := by
  simp [productState, Finset.sum_range_succ]

/-- Test 2c: the diagonal entry `(V_A ⊗ 1 + 1 ⊗ V_B)_{(0,0),(0,0)} = 1 + 2 = 3`. -/
private theorem pairPerturbation_00 :
    pairPerturbation VA₂ VB₂ ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (0 : Fin 2)) = 3 := by
  norm_num [pairPerturbation, VA₂, VB₂, kroneckerMap_apply]

/-- Test 2d: the first-order composite energy `E⁽¹⁾ = ⟨g|V|g⟩ = 3`, straight from the
recursion. -/
example : rsEnergy (pairEnergy eA₂ eB₂) (pairPerturbation VA₂ VB₂)
    ((0 : Fin 2), (0 : Fin 2)) 1 = 3 := by
  rw [rsEnergy, show rsState (pairEnergy eA₂ eB₂) (pairPerturbation VA₂ VB₂)
      ((0 : Fin 2), (0 : Fin 2)) 0 = Pi.single ((0 : Fin 2), (0 : Fin 2)) 1 by rw [rsState],
    mulVec_single_one]
  exact pairPerturbation_00

end Coelestis.QuantumFoundations.Test.RSAdditivity
