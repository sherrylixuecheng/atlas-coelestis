import Coelestis.Nuclear.BatemanChain

/-!
# Bateman chain tests

Witness: the decay constants `λ_i = i + 1` (so `λ_0 = 1`, `λ_1 = 2`, `λ_2 = 3`) are positive and
pairwise distinct, so every hypothesis of the rate-equation, initial-value and uniqueness theorems
holds for the three-member chain `n = 2`.

Known answer: for `λ_0 = 1`, `λ_1 = 2` and `N₀ = 1` the first daughter is
`N_1(t) = e^{−t} − e^{−2t}` (the textbook two-member result; it also matches the NR-03 test
`daughter_one_two`). For three members with the same constants, the direct expansion of the closed
form gives `N_2(t) = e^{−t} − 2e^{−2t} + e^{−3t}`, whose value at `t = 0` is `0`.
-/

namespace Coelestis.Nuclear.Test

open ChemPaperLib.NuclearAndRadiochemistry.DecayChains

/-- Distinct decay constants `λ_i = i + 1`. -/
private theorem injOn_succ_cast (n : ℕ) : Set.InjOn (fun i : ℕ => (i : ℝ) + 1) (Set.Iic n) := by
  intro a _ b _ hab
  simpa using hab

/-- Non-vacuity: the constants are positive and distinct, and the three-member chain satisfies
the daughter rate equation and starts empty. -/
example :
    (∀ i : ℕ, 0 < (i : ℝ) + 1) ∧
      batemanChain (fun i : ℕ => (i : ℝ) + 1) 1 2 0 = 0 ∧
      ∀ t, HasDerivAt (batemanChain (fun i : ℕ => (i : ℝ) + 1) 1 2)
        ((((1 : ℕ) : ℝ) + 1) * batemanChain (fun i : ℕ => (i : ℝ) + 1) 1 1 t -
          (((1 + 1 : ℕ) : ℝ) + 1) * batemanChain (fun i : ℕ => (i : ℝ) + 1) 1 2 t) t :=
  ⟨fun i => by positivity, batemanChain_at_zero_of_pos (by norm_num) (injOn_succ_cast 2) 1,
    fun t => hasDerivAt_batemanChain_succ (k := 1) (injOn_succ_cast 2) 1 t⟩

/-- Known answer: with `λ_0 = 1`, `λ_1 = 2`, `N₀ = 1`, `N_1(t) = e^{−t} − e^{−2t}`. -/
private theorem batemanChain_one_two (t : ℝ) :
    batemanChain (fun i : ℕ => (i : ℝ) + 1) 1 1 t = Real.exp (-t) - Real.exp (-(2 * t)) := by
  rw [batemanChain_one, batemanN2]
  norm_num

/-- Known answer: the three-member chain with `λ = 1, 2, 3` and `N₀ = 1`,
`N_2(t) = e^{−t} − 2e^{−2t} + e^{−3t}`, by direct expansion of the closed form. -/
private theorem batemanChain_two_three (t : ℝ) :
    batemanChain (fun i : ℕ => (i : ℝ) + 1) 1 2 t =
      Real.exp (-t) - 2 * Real.exp (-(2 * t)) + Real.exp (-(3 * t)) := by
  have h01 : (0 : ℕ) ≠ 1 := by norm_num
  have h02 : (0 : ℕ) ≠ 2 := by norm_num
  have h12 : (1 : ℕ) ≠ 2 := by norm_num
  have r2 : Finset.range 2 = {0, 1} := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  have h0 : (Finset.range (2 + 1)).erase 0 = {1, 2} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  have h1 : (Finset.range (2 + 1)).erase 1 = {0, 2} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  have h2 : (Finset.range (2 + 1)).erase 2 = {0, 1} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [batemanChain, Finset.sum_range_succ _ 2, r2, Finset.sum_pair h01, h0, h1, h2,
    Finset.prod_pair h01, Finset.prod_pair h12, Finset.prod_pair h02, Finset.prod_pair h01]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  ring_nf

end Coelestis.Nuclear.Test
