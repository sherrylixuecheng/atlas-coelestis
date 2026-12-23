import Coelestis.Thermodynamics.ReversibleOnsagerCorrelations

/-! TH-29 · Tests for `reversible_onsager_correlation_sum` and
`reversible_transition_pow_balance`.

Witness: the two-state swap chain with uniform equilibrium weights `π = (1/2, 1/2)`,
observables the occupation indicators of states 0 and 1, and the lag weight that keeps
lags 0 and 1 only (so summability holds). Every hypothesis is discharged. Known answer:
the lag-1 cross correlation is `1/2`. -/

set_option autoImplicit false

namespace Coelestis.Thermodynamics

open Matrix Finset

private def swapTransition : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 0 else 1

private lemma swap_balance :
    ∀ i j : Fin 2, (1 / 2 : ℝ) * swapTransition i j = (1 / 2 : ℝ) * swapTransition j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [swapTransition]

-- Detailed balance at lag 3.
example : ∀ i j : Fin 2, (1 / 2 : ℝ) * (swapTransition ^ 3) i j =
    (1 / 2 : ℝ) * (swapTransition ^ 3) j i :=
  reversible_transition_pow_balance swapTransition (fun _ => 1 / 2) swap_balance 3

-- Reciprocity of the integrated cross correlations between the two occupations.
example :
    let w : ℕ → ℝ := fun n => if n ≤ 1 then 1 else 0
    let f : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    let g : Fin 2 → ℝ := fun j => if j = 1 then 1 else 0
    Summable (fun n => w n * ∑ i, ∑ j,
        ((1 / 2 : ℝ) * (swapTransition ^ n) i j) * (g i * f j)) ∧
      (∑' n, w n * ∑ i, ∑ j, ((1 / 2 : ℝ) * (swapTransition ^ n) i j) * (f i * g j)) =
        ∑' n, w n * ∑ i, ∑ j, ((1 / 2 : ℝ) * (swapTransition ^ n) i j) * (g i * f j) := by
  intro w f g
  refine reversible_onsager_correlation_sum swapTransition (fun _ => 1 / 2) f g w
    swap_balance ?_
  refine summable_of_ne_finset_zero (s := Finset.range 2) fun n hn => ?_
  have hn2 : ¬ n ≤ 1 := by
    rw [Finset.mem_range] at hn
    omega
  simp only [w, hn2, if_false, zero_mul]

example :
    ∀ i j : Fin 2, (1 / 2 : ℝ) * swapTransition i j = (1 / 2 : ℝ) * swapTransition j i :=
  swap_balance

-- Known answer: lag-1 correlation of occupation of 0 then 1.
example : (∑ i : Fin 2, ∑ j : Fin 2,
    ((1 / 2 : ℝ) * (swapTransition ^ 1) i j) *
      ((if i = 0 then 1 else 0) * (if j = 1 then 1 else 0))) = 1 / 2 := by
  norm_num [swapTransition, Fin.sum_univ_two]

end Coelestis.Thermodynamics
