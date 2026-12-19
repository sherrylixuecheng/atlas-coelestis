import Coelestis.CondensedMatter.HubbardDimerUpperModes

open Coelestis.CondensedMatter

open Matrix DFT.Lattice.TDDFT

example : hubD 0 3 *ᵥ ![1, 0, 0, -1] = (3 : ℝ) • (![1, 0, 0, -1] : Fin 4 → ℝ) :=
  hubbard_dimer_antisymmetric_double 0 3

example : hubD 1 0 *ᵥ ![-2, 2, 2, -2] = (2 : ℝ) • (![-2, 2, 2, -2] : Fin 4 → ℝ) := by
  have hs : Real.sqrt 16 = 4 := by convert Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4) using 1 <;> norm_num
  have h := (hubbard_dimer_upper_symmetric (t := 1) 0 (by norm_num)).2
  norm_num [hs] at h ⊢
  exact h
