import Coelestis.RateTheory.VariationalTST

/-!
# RT-06 · Variational TST tests

Non-vacuity: with the symmetric barrier `W(s) = 1 − s²` on `[-1, 1]`, `C = 2`, `β = 1` and exact
rate `k = 1/2`, every hypothesis holds: `W` is continuous, and `k_TST(s) = 2 exp(−(1 − s²)) ≥ 2/e > 1/2`.
Known answers: `W` is maximal at the barrier top `s = 0`, where `k_TST(0) = 2 exp(−1)`, so the
variational infimum over `[-1, 1]` is `2 exp(−1)`; at the reactant edge `s = ±1`, `k_TST = 2`.
The bound over an abstract family of three surfaces with fluxes `3, 2, 5` holds for `k = 1`.
-/

namespace Coelestis.RateTheory.Test

open Real Set

/-- Symmetric model barrier on `[-1, 1]` with its top at `s = 0`. -/
private def barrier (s : ℝ) : ℝ := 1 - s ^ 2

example : tstRate 2 1 barrier 0 = 2 * exp (-1) := by norm_num [tstRate, barrier]

example : tstRate 2 1 barrier 1 = 2 := by norm_num [tstRate, barrier]

private lemma barrier_isMaxOn : IsMaxOn barrier (Icc (-1) 1) 0 := by
  intro s _
  simp only [mem_ofPred_eq, barrier]
  nlinarith [sq_nonneg s]

/-- The model satisfies the TST upper-bound hypothesis with exact rate `k = 1/2`. -/
private lemma barrier_bound : ∀ s ∈ Icc (-1 : ℝ) 1, (1 / 2 : ℝ) ≤ tstRate 2 1 barrier s := by
  intro s _
  unfold tstRate barrier
  have h1 : (-1 : ℝ) ≤ -(1 * (1 - s ^ 2)) := by nlinarith [sq_nonneg s]
  have h2 : exp (-1) ≤ exp (-(1 * (1 - s ^ 2))) := exp_le_exp.2 h1
  have h3 : (1 : ℝ) / 3 ≤ exp (-1) := by
    have hm : exp (-1) * exp 1 = 1 := by rw [← exp_add]; norm_num
    have he : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
    nlinarith [exp_pos (-1 : ℝ)]
  linarith

/-- The variational infimum on `[-1, 1]` is the barrier-top value `2 exp(−1)`. -/
example : (⨅ s : Icc (-1 : ℝ) 1, tstRate 2 1 barrier s) = 2 * exp (-1) := by
  obtain ⟨sStar, hs, hMax, _, hinf⟩ :=
    vtst_exists_minimizer 2 1 barrier (-1) 1 (by norm_num)
      (by unfold barrier; fun_prop) (by norm_num) (by norm_num)
  have hW : barrier sStar = barrier 0 := le_antisymm (barrier_isMaxOn hs) (hMax (by norm_num))
  rw [hinf, hW]
  norm_num [barrier]

example : (1 / 2 : ℝ) ≤ tstRate 2 1 barrier 0 ∧
    ∀ s ∈ Icc (-1 : ℝ) 1, tstRate 2 1 barrier 0 ≤ tstRate 2 1 barrier s :=
  rate_le_tstRate_at_max 2 1 barrier (-1) 1 (1 / 2) 0 (by norm_num) (by norm_num) barrier_isMaxOn
    (by norm_num) barrier_bound

/-- Abstract family of three surfaces with one-way fluxes `3, 2, 5` and exact rate `1`. -/
example : (1 : ℝ) ≤ ⨅ i : Fin 3, ![(3 : ℝ), 2, 5] i := by
  refine (rate_le_iInf_tstRate _ 1 ?_).1
  intro i; fin_cases i <;> norm_num

example (kB h R T : ℝ) :
    tstRate (kB * T / h) (1 / (R * T)) barrier 0 =
      Stoodfast.Chemistry.eyringRate kB h R T 1 0 := by
  rw [tstRate_eq_eyringRate]; norm_num [barrier]

end Coelestis.RateTheory.Test
