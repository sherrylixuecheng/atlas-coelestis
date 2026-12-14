import Coelestis.RateTheory.RRKM

/-!
# RT-07 · RRKM theory tests

Non-vacuity: `h = 1`, all frequencies positive and `E₀ = 1 > 0` satisfy every hypothesis.
Known answers with `h = 1`:
* `s = 1` (`n = 0`, reactant frequency `ν = 2`, no transition-state mode): `N‡ = 1`,
  `ρ = 1/2`, so `k(E) = 2 = ν̄` for every `E > E₀`.
* `s = 2` (`ν = (2, 3)`, `ν‡ = 4`, `E₀ = 1`, `E = 2`): `N‡(1) = 1/4`, `ρ(2) = 2/6 = 1/3`,
  `k = (1/4)/(1/3) = 3/4 = (6/4)(1 − 1/2)`.
* `s = 3` (`ν = (1, 1, 1)`, `ν‡ = (1, 1)`, `E₀ = 1`, `E = 3`): `N‡(2) = 4/2 = 2`,
  `ρ(3) = 9/2`, `k = 4/9 = (1 − 1/3)²`.
Below threshold the rate is `0`.
-/

namespace Coelestis.RateTheory.Test

open Filter Topology Set

/-- The hypotheses are jointly satisfiable. -/
example : (0 : ℝ) < 1 ∧ (∀ i : Fin 2, (0 : ℝ) < ![2, 3] i) ∧ (∀ i : Fin 1, (0 : ℝ) < ![4] i) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i; norm_num

/-- `s = 1`: direct evaluation of the RRKM ratio. -/
example : rrkmRate (classicalSumStates (1 : ℝ) (![] : Fin 0 → ℝ))
    (classicalDensity (1 : ℝ) ![2]) 1 1 5 = 2 := by
  norm_num [rrkmRate, classicalSumStates, classicalDensity]

/-- `s = 2`: direct evaluation `k(2) = 3/4`. -/
example : rrkmRate (classicalSumStates (1 : ℝ) ![4]) (classicalDensity (1 : ℝ) ![2, 3]) 1 1 2
    = 3 / 4 := by
  norm_num [rrkmRate, classicalSumStates, classicalDensity, Fin.prod_univ_succ]

/-- `s = 2`: the Kassel form gives the same number. -/
example : kasselRate (![2, 3] : Fin 2 → ℝ) ![4] 1 2 = 3 / 4 := by
  norm_num [kasselRate, Fin.prod_univ_succ]

/-- `s = 3`: direct evaluation `k(3) = 4/9`. -/
example : rrkmRate (classicalSumStates (1 : ℝ) ![1, 1]) (classicalDensity (1 : ℝ) ![1, 1, 1])
    1 1 3 = 4 / 9 := by
  norm_num [rrkmRate, classicalSumStates, classicalDensity, Fin.prod_univ_succ,
    Nat.factorial]

/-- Below threshold the rate vanishes. -/
example : rrkmRate (classicalSumStates (1 : ℝ) ![4]) (classicalDensity (1 : ℝ) ![2, 3]) 1 1 (1/2)
    = 0 := by
  norm_num [rrkmRate]

/-- The reduction theorem applied at the `s = 2` test point. -/
example : rrkmRate (classicalSumStates (1 : ℝ) ![4]) (classicalDensity (1 : ℝ) ![2, 3]) 1 1 2
    = kasselRate (![2, 3] : Fin 2 → ℝ) ![4] 1 2 :=
  rrkm_classical_eq_kassel 1 ![2, 3] ![4] 1 (by norm_num)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i; norm_num) (by norm_num) 2

/-- High-energy limit at the `s = 2` test point: `k → 6/4 = 3/2`. -/
example : Tendsto (rrkmRate (classicalSumStates (1 : ℝ) ![4]) (classicalDensity (1 : ℝ) ![2, 3])
    1 1) atTop (𝓝 (3 / 2)) := by
  have h := rrkm_classical_tendsto_atTop 1 (![2, 3] : Fin 2 → ℝ) ![4] 1 (by norm_num)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i; norm_num) (by norm_num)
  norm_num [Fin.prod_univ_succ] at h
  exact h

/-- Strict monotonicity at the `s = 2` test point, e.g. `k(2) < k(3)`. -/
example : rrkmRate (classicalSumStates (1 : ℝ) ![4]) (classicalDensity (1 : ℝ) ![2, 3]) 1 1 2 <
    rrkmRate (classicalSumStates (1 : ℝ) ![4]) (classicalDensity (1 : ℝ) ![2, 3]) 1 1 3 :=
  rrkm_classical_strictMonoOn 1 (![2, 3] : Fin 2 → ℝ) ![4] 1 (by norm_num)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The classical sum of states of two oscillators (`ν = (2, 3)`, `h = 1`) is `E²/12`, and its
derivative at `E = 3` is the density `3/6 = 1/2`. -/
example : HasDerivAt (classicalSumStates (1 : ℝ) (![2, 3] : Fin 2 → ℝ)) (1 / 2) 3 := by
  have h := classicalSumStates_hasDerivAt (1 : ℝ) (![2, 3] : Fin 2 → ℝ) 3
  norm_num [classicalDensity, Fin.prod_univ_succ] at h
  exact h

/-- Thermal average at the `s = 2` test point with `k_B T = 1`: `ν̄ e^{−1} = (3/2) e^{−1}`. -/
example :
    (∫ E in Ioi (0 : ℝ), rrkmRate (classicalSumStates (1 : ℝ) ![4])
        (classicalDensity (1 : ℝ) ![2, 3]) 1 1 E * classicalDensity (1 : ℝ) ![2, 3] E *
          Real.exp (-E / (1 * 1))) /
      (∫ E in Ioi (0 : ℝ), classicalDensity (1 : ℝ) ![2, 3] E * Real.exp (-E / (1 * 1))) =
      3 / 2 * Real.exp (-1 / (1 * 1)) := by
  rw [rrkm_classical_thermal_average 1 (![2, 3] : Fin 2 → ℝ) ![4] 1 (by norm_num)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i; norm_num) (by norm_num)
    1 1 (by norm_num) (by norm_num)]
  norm_num [Fin.prod_univ_succ]

end Coelestis.RateTheory.Test
