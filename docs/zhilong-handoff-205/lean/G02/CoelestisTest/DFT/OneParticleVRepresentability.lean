import Coelestis.DFT.OneParticleVRepresentability
import Mathlib.Tactic.FinCases

/-!
# Tests for DF-06 · an unconnected empty site is allowed, a connected one is not

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.DFT

open Coelestis.DFT

open QM.Finite Matrix

/-- Two uncoupled sites: the density `(1,0)` is representable. -/
example : ∃ v ψ : Fin 2 → ℝ, IsGroundState ((0 : Matrix (Fin 2) (Fin 2) ℝ) + diagonal v) ψ ∧
    ∀ i, ψ i ^ 2 = (![1, 0] : Fin 2 → ℝ) i := by
  refine (one_particle_density_representable_iff 0 (by simp [Matrix.IsSymm]) (by simp)
    ![1, 0] ?_ (by simp [Fin.sum_univ_two])).mpr (by simp)
  intro i
  fin_cases i <;> simp

/-- Two sites coupled by hopping `-1`: the density `(1,0)` is not representable. -/
example : ¬ ∃ v ψ : Fin 2 → ℝ, IsGroundState (!![0, -1; -1, 0] + diagonal v) ψ ∧
    ∀ i, ψ i ^ 2 = (![1, 0] : Fin 2 → ℝ) i := by
  intro h
  have hOff : ∀ i j : Fin 2, i ≠ j → (!![0, -1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j ≤ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hSymm : (!![0, -1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hNonneg : ∀ i : Fin 2, 0 ≤ (![1, 0] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> simp
  have hCut := (one_particle_density_representable_iff _ hSymm hOff ![1, 0] hNonneg
    (by simp [Fin.sum_univ_two])).mp h 1 0 (by simp) (by simp)
  norm_num at hCut

end CoelestisTest.DFT
