import Coelestis.SpecialRelativity.MaximalProperTime

set_option autoImplicit false

namespace Coelestis.SpecialRelativity

open Set Lightlike

/-- Tangent of the inertial worldline `s ↦ s • (5/4, 3/4)` (speed `3/5`, Lorentz factor `5/4`). -/
private lemma deriv_inertial (t : ℝ) :
    deriv (fun s : ℝ => s • (![5 / 4, 3 / 4] : Fin 2 → ℝ)) t = ![5 / 4, 3 / 4] := by
  simpa using ((hasDerivAt_id t).smul_const (![5 / 4, 3 / 4] : Fin 2 → ℝ)).deriv

private lemma isFutureTimelike_vel : IsFutureTimelike (![5 / 4, 3 / 4] : Fin 2 → ℝ) :=
  And.intro (by rw [mSq_eq]; norm_num [spatialSq, Fin.sum_univ_one, Matrix.cons_val_succ])
    (by norm_num)

private lemma tau_vel : tau (![5 / 4, 3 / 4] : Fin 2 → ℝ) = 1 := by
  rw [tau, mSq_eq]
  norm_num [spatialSq, Fin.sum_univ_one, Matrix.cons_val_succ]

-- Non-vacuity: the hypotheses hold together for an inertial clock moving at speed 3/5.
example : ContDiff ℝ 1 (fun s : ℝ => s • (![5 / 4, 3 / 4] : Fin 2 → ℝ)) ∧
    ∀ t ∈ Icc (0 : ℝ) 2,
      IsFutureTimelike (deriv (fun s : ℝ => s • (![5 / 4, 3 / 4] : Fin 2 → ℝ)) t) :=
  ⟨by fun_prop, fun t _ => by rw [deriv_inertial]; exact isFutureTimelike_vel⟩

-- Known answer: the inertial worldline attains the bound (equality case, tangent = chord / 2),
-- and the maximal proper time over coordinate time 2 · (5/4) is 2.
example : properTime (fun s : ℝ => s • (![5 / 4, 3 / 4] : Fin 2 → ℝ)) 0 2 = 2 := by
  have heq := (properTime_eq_tau_displacement_iff
    (fun s : ℝ => s • (![5 / 4, 3 / 4] : Fin 2 → ℝ)) (a := 0) (b := 2) (by norm_num)
    (by fun_prop) (fun t _ => by rw [deriv_inertial]; exact isFutureTimelike_vel)).mpr
    (fun t _ => ⟨1 / 2, by norm_num, by
      rw [deriv_inertial]
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring⟩)
  rw [heq]
  show tau ((2 : ℝ) • (![5 / 4, 3 / 4] : Fin 2 → ℝ) -
      (0 : ℝ) • (![5 / 4, 3 / 4] : Fin 2 → ℝ)) = 2
  rw [zero_smul, sub_zero, tau_smul (c := 2) (by norm_num), tau_vel, mul_one]

end Coelestis.SpecialRelativity
