import Coelestis.Environmental.RayleighDistillation

/-!
# Tests for EG-04 · Rayleigh distillation fractionation

1. **The hypotheses can hold together** (the statements are not vacuous): for any `α`, `L0 > 0`
   and `H0`, the explicit solution `x ↦ H0 (x / L0) ^ α` satisfies Rayleigh's law on `(0, L0)`,
   is continuous on `(0, L0]` and starts at `H0`, so it meets every hypothesis of
   `rayleigh_residual_ratio` and `rayleigh_product_ratio`.
2. **Known answer**: `α = 2`, `L0 = 1`, `H0 = 1` (so `R₀ = 1`), half the light isotope removed
   (`f = 1/2`). The law gives `N_h = x²`, so the residual ratio is `R = 1/4 / (1/2) = 1/2 = f ^ (α - 1)`
   and the accumulated product has `(1 - 1/4) / (1 - 1/2) = 3/2 = (1 - f²) / (1 - f)`.
3. **No fractionation** (`α = 1`): the residual ratio stays at `R₀`.
-/

namespace Coelestis.Environmental.Test

open Set
open ChemPaperLib.NuclearAndRadiochemistry.IsotopeAndStability (rayleighR)

/-- Test 1: the explicit solution satisfies all hypotheses of the uniqueness theorems. -/
example (α L0 H0 : ℝ) (hL0 : 0 < L0) :
    ∃ H : ℝ → ℝ, (∀ x ∈ Ioo 0 L0, HasDerivAt H (α * H x / x) x) ∧
      ContinuousOn H (Ioc 0 L0) ∧ H L0 = H0 := by
  obtain ⟨hD, hI⟩ := rayleigh_solution α L0 H0 hL0
  refine ⟨fun y => H0 * (y / L0) ^ α, fun x hx => hD x hx.1, ?_, hI⟩
  intro x hx
  exact (hD x hx.1).continuousAt.continuousWithinAt

/-- The explicit solution for `α = 2`, `L0 = H0 = 1`. -/
private noncomputable def Hsq : ℝ → ℝ := fun y => 1 * (y / 1) ^ (2 : ℝ)

private theorem Hsq_law : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt Hsq (2 * Hsq x / x) x :=
  fun x hx => (rayleigh_solution 2 1 1 one_pos).1 x hx.1

private theorem Hsq_cont : ContinuousOn Hsq (Ioc 0 1) := fun x hx =>
  ((rayleigh_solution 2 1 1 one_pos).1 x hx.1).continuousAt.continuousWithinAt

private theorem Hsq_init : Hsq 1 = 1 := (rayleigh_solution 2 1 1 one_pos).2

/-- Test 2a: residual ratio at `f = 1/2` is `1/2`. -/
example : Hsq (1 / 2) / (1 / 2) = 1 / 2 := by
  rw [rayleigh_residual_ratio Hsq_law Hsq_cont Hsq_init (1 / 2) ⟨by norm_num, by norm_num⟩]
  simp only [rayleighR]
  norm_num

/-- Test 2b: accumulated product ratio at `f = 1/2` is `3/2`. -/
example : (1 - Hsq (1 / 2)) / (1 - 1 / 2) = 3 / 2 := by
  rw [rayleigh_product_ratio Hsq_law Hsq_cont Hsq_init (1 / 2) ⟨by norm_num, by norm_num⟩]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- Test 2c: directly from the definition, `N_h = x²` gives the same residual ratio. -/
example : Hsq (1 / 2) = 1 / 4 := by
  simp only [Hsq]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- Test 3: with `α = 1` the residual ratio stays at `R₀`. -/
example {L0 H0 : ℝ} {H : ℝ → ℝ} (hLaw : ∀ x ∈ Ioo 0 L0, HasDerivAt H (1 * H x / x) x)
    (hCont : ContinuousOn H (Ioc 0 L0)) (hInit : H L0 = H0) (x : ℝ) (hx : x ∈ Ioc 0 L0) :
    H x / x = H0 / L0 := by
  rw [rayleigh_residual_ratio hLaw hCont hInit x hx]
  simp [rayleighR]

end Coelestis.Environmental.Test
