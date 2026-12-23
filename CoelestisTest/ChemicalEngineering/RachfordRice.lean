import Coelestis.ChemicalEngineering.RachfordRice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the Rachford–Rice equation

Binary feed `z = (1/2, 1/2)` with `K = (2, 1/2)`.

1. **Known answer**: `f(1/2) = 0`, since `(1/2)/(3/2) = (1/4)/(3/4) = 1/3`.
2. **Known answer**: `f(0) = Σ zᵢ Kᵢ - 1 = 1/4`.
3. **Non-vacuity of `rachfordRice_existsUnique_root`**: the feed satisfies every hypothesis
   (`Σ zᵢ Kᵢ = 5/4 > 1`, `Σ zᵢ / Kᵢ = 5/4 > 1`), so `V = 1/2` is the unique root in `(0, 1)`.
-/

namespace Coelestis.ChemicalEngineering.Test

open Coelestis.ChemicalEngineering

/-- Feed fractions. -/
private noncomputable def z : Fin 2 → ℝ := ![1/2, 1/2]
/-- Equilibrium ratios. -/
private noncomputable def K : Fin 2 → ℝ := ![2, 1/2]

/-- Test 1. -/
private theorem rr_half : rachfordRice z K (1 / 2) = 0 := by
  simp [rachfordRice, Fin.sum_univ_two, z, K]
  norm_num

/-- Test 2. -/
example : rachfordRice z K 0 = 1 / 4 := by
  rw [rachfordRice_zero (by simp [Fin.sum_univ_two, z]; norm_num)]
  simp [Fin.sum_univ_two, z, K]
  norm_num

/-- Test 3. -/
example : ∀ V, V ∈ Set.Ioo (0 : ℝ) 1 → rachfordRice z K V = 0 → V = 1 / 2 := by
  have hz : ∀ i, 0 ≤ z i := fun i => by fin_cases i <;> norm_num [z]
  have hK : ∀ i, 0 < K i := fun i => by fin_cases i <;> norm_num [K]
  obtain ⟨W, _, hUniq⟩ := rachfordRice_existsUnique_root hz
    (by simp [Fin.sum_univ_two, z]; norm_num) hK
    (by norm_num [Fin.sum_univ_two, z, K]) (by norm_num [Fin.sum_univ_two, z, K])
  intro V hV hfV
  rw [hUniq V ⟨hV, hfV⟩, hUniq (1 / 2) ⟨⟨by norm_num, by norm_num⟩, rr_half⟩]

end Coelestis.ChemicalEngineering.Test
