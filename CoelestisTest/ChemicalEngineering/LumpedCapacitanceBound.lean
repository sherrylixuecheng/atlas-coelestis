import Coelestis.ChemicalEngineering.LumpedCapacitanceBound

/-!
# CE-29 · Tests for the lumped-capacitance `O(Bi)` bound (gap row 21)

1. **Known answers.** `Bi = h N / K = 2` and `λ = h / (N c) = 1/8` for `N = 4`, `K = 2`, `h = 1`,
   `c = 2`; the cell balance of the profile `j²` in an interior cell is the discrete Laplacian
   value `2`; the surface cell of a two-cell chain with temperatures `(2, 1)` and `h = 3`
   receives `1 − 3 = −2`.
2. **Non-vacuity.** One cell (`N = 1`) with `c = K = h = θ₀ = 1` cooling as `e^{−t}` satisfies
   every hypothesis of `lumped_capacitance_sup_bound`.
-/

namespace Coelestis.ChemicalEngineering.Test

open Coelestis.ChemicalEngineering

/-- Test 1a: Biot number and lumped rate for `N = 4`, `K = 2`, `h = 1`, `c = 2`. -/
example : biotNumber 4 2 1 = 2 ∧ lumpedRate 4 2 1 = 1 / 8 := by
  constructor <;> norm_num [biotNumber, lumpedRate]

/-- Test 1b: interior cell, profile `j²`: `(0 − 1) + (4 − 1) = 2`. -/
example : netFlux 3 1 0 (fun j => (j : ℝ) ^ 2) 1 = 2 := by
  norm_num [netFlux]

/-- Test 1c: surface cell of a two-cell chain, temperatures `(2, 1)`, `h = 3`. -/
example : netFlux 2 1 3 (fun j => if j = 0 then 2 else 1) 1 = -2 := by
  norm_num [netFlux]

/-- Test 2: non-vacuity witness, a single cell cooling as `e^{−t}`. -/
example : ∀ i < 1, ∀ t, 0 ≤ t →
    |Real.exp (-t) - 1 * Real.exp (-lumpedRate 1 1 1 * t)| ≤ 3 / 2 * biotNumber 1 1 1 * |1| := by
  refine lumped_capacitance_sup_bound (N := 1) (c := 1) (K := 1) (h := 1) (θ₀ := 1) one_pos
    one_pos zero_le_one (fun _ t => Real.exp (-t)) ?_ ?_ ?_
  · intro i _
    exact (by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).continuousOn
  · intro i hi t _
    obtain rfl : i = 0 := by omega
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg (x := t))
    convert h1 using 1
    simp [netFlux]
  · intro i _
    simp

end Coelestis.ChemicalEngineering.Test
