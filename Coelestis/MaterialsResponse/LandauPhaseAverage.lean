import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Phase-averaged two-dimensional Landau response (MR-20)

For a two-dimensional parabolic band with per-spin constant density of
states g, take equally spaced orbital levels (j+1/2)h of degeneracy gh
per spin. For m occupied levels the exact zero-temperature reduced grand
potential differs from zero field by g(mh−μ)². In a uniform average of the
level-filling phase on [−1/2,1/2], this correction becomes gh²/12. With
h=2 μ_B B, the orbital quadratic coefficient is minus one third of the
Pauli spin coefficient obtained from shifts ±μ_B B. This is an averaged
two-dimensional result and leaves the three-dimensional weak-field limit open.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

/-- Sum the occupied Landau levels and isolate the oscillatory correction. -/
theorem landau_filled_levels (g h μ : ℝ) (m : ℕ) :
    -2 * g * h * (∑ j ∈ Finset.range m, (μ - ((j : ℝ) + 1 / 2) * h)) =
      -g * μ ^ 2 + g * ((m : ℝ) * h - μ) ^ 2 := by
  have hSum : (∑ j ∈ Finset.range m, (μ - ((j : ℝ) + 1 / 2) * h)) =
      (m : ℝ) * μ - h * (m : ℝ) ^ 2 / 2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
  rw [hSum]
  ring

/-- A uniform filling-phase average gives the orbital-to-spin ratio of −1/3. -/
theorem landau_uniform_phase_response (g moment B : ℝ) :
    (∫ u in (-1 / 2 : ℝ)..(1 / 2), g * (2 * moment * B) ^ 2 * u ^ 2) =
      -( (-g / 2) * ((moment * B) ^ 2 + (-moment * B) ^ 2)) / 3 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

end Coelestis.MaterialsResponse
