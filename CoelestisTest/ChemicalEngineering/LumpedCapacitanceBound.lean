import Coelestis.ChemicalEngineering.LumpedCapacitanceBound

/-!
# CE-29 · Tests for the lumped-capacitance `O(Bi)` bound (gap row 21)

1. **Known answers.** `Bi = h N / K = 2` and `λ = h / (N c) = 1/8` for `N = 4`, `K = 2`, `h = 1`,
   `c = 2`; the cell balance of the profile `j²` in an interior cell is the discrete Laplacian
   value `2`; the surface cell of a two-cell chain with temperatures `(2, 1)` and `h = 3`
   receives `1 − 3 = −2`.
2. **Non-vacuity.** One cell (`N = 1`) with `c = K = h = θ₀ = 1` cooling as `e^{−t}` satisfies
   every hypothesis of `lumped_capacitance_sup_bound`.
3. **Non-degenerate witness (two interacting cells, small Biot number).** `N = 2`, `c = 1`,
   `K = 56`, `h = 15`, so `Bi = 15/28 < 2/3` (the regime where the bound is not implied by
   `0 ≤ θ ≤ θ₀`) and `λ = 15/2`. The cell equations `θ₀' = K (θ₁ − θ₀)`,
   `θ₁' = K (θ₀ − θ₁) − h θ₁` have the eigenvalues `−7` and `−120`; the solution with
   `θ₀(0) = θ₁(0) = 1` is
   `θ₀ = (120 e^{−7t} − 7 e^{−120t})/113`, `θ₁ = (105 e^{−7t} + 8 e^{−120t})/113`, and it
   satisfies every hypothesis of `lumped_capacitance_sup_bound`. Known answers: `Bi = 15/28`,
   `λ = 15/2`.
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

/-- Test 3: `Bi = 15/28` and `λ = 15/2` for `N = 2`, `c = 1`, `K = 56`, `h = 15`. -/
example : biotNumber 2 56 15 = 15 / 28 ∧ lumpedRate 2 1 15 = 15 / 2 := by
  constructor <;> norm_num [biotNumber, lumpedRate]

private lemma hasDerivAt_exp_const_mul (k t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (k * s)) (k * Real.exp (k * t)) t :=
  (((hasDerivAt_id' t).const_mul k).exp).congr_deriv (by ring)

/-- Test 3: the exact two-cell solution with `K = 56`, `h = 15`, `c = 1`, `θ₀ = 1`. -/
private noncomputable def twoCell (i : ℕ) (t : ℝ) : ℝ :=
  if i = 0 then 120 / 113 * Real.exp (-7 * t) - 7 / 113 * Real.exp (-120 * t)
  else 105 / 113 * Real.exp (-7 * t) + 8 / 113 * Real.exp (-120 * t)

private lemma twoCell_zero :
    twoCell 0 = fun t => 120 / 113 * Real.exp (-7 * t) - 7 / 113 * Real.exp (-120 * t) := by
  funext t
  simp [twoCell]

private lemma twoCell_one :
    twoCell 1 = fun t => 105 / 113 * Real.exp (-7 * t) + 8 / 113 * Real.exp (-120 * t) := by
  funext t
  simp [twoCell]

/-- Test 3: non-vacuity with two interacting cells and `Bi = 15/28 < 2/3`. -/
example : ∀ i < 2, ∀ t, 0 ≤ t →
    |twoCell i t - 1 * Real.exp (-lumpedRate 2 1 15 * t)| ≤ 3 / 2 * biotNumber 2 56 15 * |1| := by
  refine lumped_capacitance_sup_bound (N := 2) (c := 1) (K := 56) (h := 15) (θ₀ := 1) one_pos
    (by norm_num) (by norm_num) twoCell ?_ ?_ ?_
  · intro i hi
    interval_cases i
    · rw [twoCell_zero]
      exact Continuous.continuousOn (by fun_prop)
    · rw [twoCell_one]
      exact Continuous.continuousOn (by fun_prop)
  · intro i hi t _
    interval_cases i
    · rw [twoCell_zero]
      refine (((hasDerivAt_exp_const_mul (-7) t).const_mul (120 / 113)).fun_sub
        ((hasDerivAt_exp_const_mul (-120) t).const_mul (7 / 113))).congr_deriv ?_
      rw [show netFlux 2 56 15 (fun j => twoCell j t) 0 = 56 * (twoCell 1 t - twoCell 0 t) by
        simp [netFlux]]
      simp only [twoCell_zero, twoCell_one]
      ring
    · rw [twoCell_one]
      refine (((hasDerivAt_exp_const_mul (-7) t).const_mul (105 / 113)).fun_add
        ((hasDerivAt_exp_const_mul (-120) t).const_mul (8 / 113))).congr_deriv ?_
      rw [show netFlux 2 56 15 (fun j => twoCell j t) 1 =
          56 * (twoCell 0 t - twoCell 1 t) + -(15 * twoCell 1 t) by
        simp [netFlux]]
      simp only [twoCell_zero, twoCell_one]
      ring
  · intro i hi
    interval_cases i <;> norm_num [twoCell]

end Coelestis.ChemicalEngineering.Test
