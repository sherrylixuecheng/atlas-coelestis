import Coelestis.CondensedMatter.LSMTwistGap

/-! Tests for `LSMTwistGap` (CD-09).

Non-degenerate instance on a two-site state space with `N = 2` bonds:
`ψ = (3/5, -4/5)` is normalized, the exchange `e = swap 0 1` on the nonempty set `S = {0}` has
oriented hopping `(3/5)(-4/5) = -12/25` (known answer). The twist angle is `π`, so both twisted
energies flip the sign of the hopping. A two-level spectrum `(-24/25, 24/25)` with the trial weight
on the excited level satisfies all hypotheses with the positive gap `48/25`, and the theorem gives
`48/25 ≤ 2π²/2`. -/

set_option autoImplicit false

open Coelestis.CondensedMatter
open scoped BigOperators

private noncomputable def lψ : Fin 2 → ℂ := fun x => ((![3 / 5, -4 / 5] : Fin 2 → ℝ) x : ℂ)

private lemma lψ_norm : ∑ x, ‖lψ x‖ ^ 2 = 1 := by
  simp [lψ, Fin.sum_univ_two, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  norm_num

/-- Known answer: the oriented hopping on the single bond `0 → 1` is `-12/25`. -/
private lemma lhop : lsmOrientedHopping lψ (Equiv.swap 0 1) {0} = ((-12 / 25 : ℝ) : ℂ) := by
  simp [lsmOrientedHopping, lψ]
  ring

private lemma lphase (b : Bool) :
    Complex.exp ((↑((if b then 2 * Real.pi / ((2 : ℕ) : ℝ)
      else -(2 * Real.pi / ((2 : ℕ) : ℝ))) : ℝ) : ℂ) * Complex.I) = -1 := by
  cases b <;> simp [Complex.exp_neg, Complex.exp_pi_mul_I]

/-- Witness: all hypotheses hold with nonempty bonds, nonzero hopping and positive gap. -/
example : (48 / 25 : ℝ) ≤ 2 * Real.pi ^ 2 / ((2 : ℕ) : ℝ) :=
  lsm_gap_of_twisted_weights (ι := Fin 2) (α := Fin 2) (N := 2) (by norm_num) lψ lψ_norm
    (fun _ => Equiv.swap 0 1) (fun _ => {0}) 0 ![-24 / 25, 24 / 25] (48 / 25) 0
    (fun _ a => if a = 1 then 1 else 0)
    (by intro b a; split <;> norm_num)
    (by intro b; simp)
    (by intro b; simp)
    (by
      intro a ha
      fin_cases a
      · exact absurd rfl ha
      · norm_num)
    (by simp [lhop]; norm_num)
    (by
      intro b
      simp only [lphase b, lhop, Fin.sum_univ_two]
      simp
      norm_num)
