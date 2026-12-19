import Coelestis.StatMech.BoseFermiOccupation

/-!
# Tests for SM-102 · Bose–Einstein and Fermi–Dirac occupations

Witness: one level at `ε = 1`, `β = log 2 > 0`, `μ = 0 < ε`, so the bosonic hypotheses hold
together and the weights are summable. Known answers: `exp(β (ε - μ)) = 2` gives Bose–Einstein
occupation `1/(2 - 1) = 1`; a level at the chemical potential has Fermi–Dirac occupation `1/2`;
one fermionic level with `ε = μ` has `Ξ_F = 1 + 1 = 2`.
-/

namespace Coelestis.StatMech

private theorem log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- The bosonic hypotheses are jointly satisfiable, and then the weights are summable. -/
example : 0 < Real.log 2 ∧ (∀ k : Fin 1, (0 : ℝ) < (fun _ : Fin 1 => (1 : ℝ)) k) ∧
    Summable (fun ν : Fin 1 → ℕ => grandWeight (Real.log 2) 0 (fun _ => 1) ν) :=
  ⟨log_two_pos', fun _ => one_pos,
    (bose_summable_iff log_two_pos').mpr fun _ => one_pos⟩

/-- Known answer: Bose–Einstein occupation `1` when `exp(β (ε - μ)) = 2`. -/
example : boseMeanOcc (Real.log 2) 0 (fun _ : Fin 1 => (1 : ℝ)) 0 = 1 := by
  rw [bose_meanOcc_eq log_two_pos' (fun _ => one_pos)]
  norm_num [boseEinstein, Real.exp_log]

/-- Known answer: a level at the chemical potential is half filled. -/
example (β μ : ℝ) : fermiMeanOcc β μ (fun _ : Fin 1 => μ) 0 = 1 / 2 := by
  rw [fermi_meanOcc_eq]
  norm_num [fermiDirac]

/-- Known answer: one fermionic level at the chemical potential gives `Ξ_F = 2`. -/
example (β μ : ℝ) : fermiXi β μ (fun _ : Fin 1 => μ) = 2 := by
  rw [fermiXi_eq_prod]
  norm_num [Fin.prod_univ_one, boltz]

end Coelestis.StatMech
