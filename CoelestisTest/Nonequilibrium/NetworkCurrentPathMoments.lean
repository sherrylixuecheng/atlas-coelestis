import Coelestis.Nonequilibrium.NetworkCurrentPathMoments

open Coelestis.Nonequilibrium
open scoped BigOperators

example (n : ℕ) :
    networkPathExpectation (fun _ _ : Unit => 1) (fun _ => 1) (fun _ _ => 0)
      n (fun _ s => s ^ 2) = 0 := by
  simpa using (network_path_corrected_moments (fun _ _ : Unit => 1)
    (fun _ => 1) (fun _ _ => 0) (by simp) (by simp) (by simp) n).2

/-! Non-degenerate instance: two states with transition matrix `P = [[1/2, 1/2], [1, 0]]`,
stationary law `π = (2/3, 1/3)`, and centered increments `d 0 0 = 1`, `d 0 1 = -1`,
`d 1 0 = 0` (the unused edge `1 → 1` carries `d 1 1 = 5`). The one-step second moment
is `1` from state `0` and `0` from state `1`. Known answer: second moment `2n/3`. -/

private noncomputable def twoP : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 1 / 2], ![1, 0]]
private noncomputable def twoπ : Fin 2 → ℝ := ![2 / 3, 1 / 3]
private noncomputable def twoD : Fin 2 → Fin 2 → ℝ := ![![1, -1], ![0, 5]]

example (n : ℕ) :
    networkPathExpectation twoP twoπ twoD n (fun _ s => s) = 0 ∧
    networkPathExpectation twoP twoπ twoD n (fun _ s => s ^ 2) = 2 * n / 3 := by
  have h := network_path_corrected_moments twoP twoπ twoD
    (by intro i; fin_cases i <;> simp [twoP, Fin.sum_univ_two] <;> norm_num)
    (by intro j; fin_cases j <;> simp [twoP, twoπ, Fin.sum_univ_two] <;> norm_num)
    (by intro i; fin_cases i <;> simp [twoP, twoD, Fin.sum_univ_two]) n
  refine ⟨h.1, ?_⟩
  rw [h.2]
  simp [twoP, twoπ, twoD, Fin.sum_univ_two]
  ring
