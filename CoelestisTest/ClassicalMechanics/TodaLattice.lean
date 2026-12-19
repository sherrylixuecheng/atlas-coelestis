import Coelestis.ClassicalMechanics.TodaLattice

/-!
# CM-26 · Tests for the Toda lattice

Witness: the two-particle Toda chain has the explicit solution
`q(t) = (−log cosh t, log cosh t)`, `p(t) = (−tanh t, tanh t)` (relative coordinate
`x = q₀ − q₁` with `ẍ = −2 eˣ`, `eˣ = sech² t`), so the hypotheses of `toda_lax_equation`
and `toda_trace_pow_const` hold together; along it `tr L² = H/2 = 1/2`. Known answers: for
`n = 2` at `q = 0`, `p = (2, −2)` the Lax matrix is `[[−1, ½], [½, 1]]`, the Hamiltonian is
`5`, the force is `(−1, 1)`, and `tr L = −(p₀ + p₁)/2`. For `n = 2` the Liouville
integrability theorem applies.
-/

namespace Coelestis.ClassicalMechanics.Test

open Matrix Real

private noncomputable def solQ (t : ℝ) : Fin 2 → ℝ := ![-Real.log (cosh t), Real.log (cosh t)]
private noncomputable def solP (t : ℝ) : Fin 2 → ℝ := ![-tanh t, tanh t]

private lemma hasDerivAt_logCosh (t : ℝ) :
    HasDerivAt (fun s => Real.log (cosh s)) (tanh t) t := by
  have h := (hasDerivAt_cosh t).log (cosh_pos t).ne'
  rwa [← tanh_eq_sinh_div_cosh] at h

private lemma hasDerivAt_tanh' (t : ℝ) :
    HasDerivAt (fun s => tanh s) (1 / cosh t ^ 2) t := by
  have h := (hasDerivAt_sinh t).div (hasDerivAt_cosh t) (cosh_pos t).ne'
  have hfun : (sinh / cosh : ℝ → ℝ) = fun s => tanh s := by
    funext s; rw [Pi.div_apply, tanh_eq_sinh_div_cosh]
  rw [hfun] at h
  convert h using 1
  rw [← cosh_sq_sub_sinh_sq t]; ring_nf

private lemma exp_logCosh (t : ℝ) :
    Real.exp (-Real.log (cosh t) - Real.log (cosh t)) = 1 / cosh t ^ 2 := by
  rw [show -Real.log (cosh t) - Real.log (cosh t) = -(2 * Real.log (cosh t)) by ring,
    Real.exp_neg, ← Real.log_rpow (cosh_pos t), Real.exp_log (by positivity)]
  norm_num

private lemma sol_hq (t : ℝ) : HasDerivAt solQ (solP t) t := by
  rw [hasDerivAt_pi]; intro i
  fin_cases i
  · simpa [solQ, solP] using (hasDerivAt_logCosh t).fun_neg
  · simpa [solQ, solP] using hasDerivAt_logCosh t

private lemma sol_hp (t : ℝ) : HasDerivAt solP (todaForce (solQ t)) t := by
  rw [hasDerivAt_pi]; intro i
  fin_cases i
  · simp only [todaForce, Fin.sum_univ_two]
    simpa [solQ, solP, exp_logCosh] using (hasDerivAt_tanh' t).fun_neg
  · simp only [todaForce, Fin.sum_univ_two]
    simpa [solQ, solP, exp_logCosh] using hasDerivAt_tanh' t

/-- The explicit two-particle solution satisfies the Lax equation. -/
example (t : ℝ) :
    HasDerivAt (fun s => todaLax (solQ s) (solP s))
      (todaLaxB (solQ t) * todaLax (solQ t) (solP t) -
        todaLax (solQ t) (solP t) * todaLaxB (solQ t)) t :=
  toda_lax_equation solQ solP sol_hq sol_hp t

/-- Along the explicit solution `tr L²` keeps its initial value `1/2`. -/
example (t : ℝ) : trace (todaLax (solQ t) (solP t) ^ 2) = 1 / 2 := by
  rw [toda_trace_pow_const solQ solP sol_hq sol_hp 2 t, ← mul_right_inj' two_ne_zero (a := (2 : ℝ)),
    ← todaHamiltonian_eq_trace]
  simp [todaHamiltonian, solQ, solP, Fin.sum_univ_two]

/-- Known answer: the Lax matrix at `q = 0`, `p = (2, −2)`. -/
example : todaLax (![0, 0] : Fin 2 → ℝ) ![2, -2] = !![-1, 1 / 2; 1 / 2, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [todaLax]

/-- Known answer: the Hamiltonian at `q = 0`, `p = (2, −2)` is `2 + 2 + 1 = 5`. -/
example : todaHamiltonian (![0, 0] : Fin 2 → ℝ) ![2, -2] = 5 := by
  simp [todaHamiltonian, Fin.sum_univ_two]; norm_num

/-- Known answer: the force at `q = 0` is `(−1, 1)`. -/
example : todaForce (![0, 0] : Fin 2 → ℝ) = ![-1, 1] := by
  ext i; fin_cases i <;> simp [todaForce, Fin.sum_univ_two]

/-- Known answer: `tr L = −(p₀ + p₁)/2`. -/
example (q p : Fin 2 → ℝ) : trace (todaLax q p) = -(p 0 + p 1) / 2 := by
  simp [Matrix.trace, todaLax, Fin.sum_univ_two]; ring

/-- The Liouville integrability theorem applies to the two-particle chain. -/
example : ∃ I : ClassicalMechanics.LiouvilleIntegrableOn Set.univ (todaPhaseHamiltonian (n := 2)),
    I.f = todaIntegral :=
  toda_liouvilleIntegrable le_rfl

end Coelestis.ClassicalMechanics.Test
