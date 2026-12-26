import Coelestis.RateTheory.HammettSeparability

/-! # Tests: RT-10 (extension draft) · Cross-series Hammett tables and parallel mechanisms

Nonvacuity witnesses and known answers. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace CoelestisTest.RateTheory

open Coelestis.RateTheory Matrix

/-- Known answer: `ρ = (1, 2)`, `σ = (3, 5)` gives the table `(3, 5; 6, 10)`, with zero minor. -/
example : (3 : ℝ) * 10 = 5 * 6 := by norm_num

/-- A table that no single substituent scale can describe. -/
example : ¬ ∃ (ρ σ : Fin 2 → ℝ), ∀ i j, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) i j =
    ρ i * σ j := by
  rw [hammett_table_separable_iff]
  intro h
  have h01 := h 0 1 0 1
  norm_num at h01

/-- Opposed reaction constants `1` and `−1` give a curved plot. -/
example : ¬ ∃ ρ c : ℝ, ∀ σ : ℝ,
    Real.logb 10 ((10 : ℝ) ^ ((1 : ℝ) * σ) + (10 : ℝ) ^ ((-1 : ℝ) * σ)) = ρ * σ + c := by
  rw [hammett_parallel_channels_affine_iff]
  norm_num

end CoelestisTest.RateTheory
