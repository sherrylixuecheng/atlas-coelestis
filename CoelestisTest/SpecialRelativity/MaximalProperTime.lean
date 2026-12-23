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

/-! SR-20: a non-inertial clock. The worldline `t ↦ (t, t²/4)` on `[0, 1]` accelerates from rest
to speed `1/2`; its velocity is not constant, so the equality criterion fails and its proper time
is strictly below the inertial value `√(1 - 1/16)`. -/

private lemma accel_deriv (t : ℝ) :
    HasDerivAt (fun t : ℝ => ![t, t * t / 4]) ![1, (1 * t + t * 1) / 4] t :=
  hasDerivAt_pi.2 fun i => by
    fin_cases i
    · exact hasDerivAt_id' t
    · exact ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const 4

private lemma accel_contDiff : ContDiff ℝ 1 (fun t : ℝ => ![t, t * t / 4]) :=
  contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop

example : properTime (fun t : ℝ => ![t, t * t / 4]) 0 1 <
    Real.sqrt ((1 - 0) ^ 2 - spatialSq ((fun t : ℝ => ![t, t * t / 4]) 1 -
      (fun t : ℝ => ![t, t * t / 4]) 0)) := by
  have hTime : ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun t : ℝ => ![t, t * t / 4]) t 0 = 1 := by
    intro t _
    rw [(accel_deriv t).deriv]
    simp
  have hSub : ∀ t ∈ Icc (0 : ℝ) 1,
      spatialSq (deriv (fun t : ℝ => ![t, t * t / 4]) t) < 1 := by
    intro t ht
    rw [(accel_deriv t).deriv]
    obtain ⟨h0, h1⟩ := ht
    simp [spatialSq]
    rw [abs_lt]
    constructor <;> linarith
  have hle := properTime_le_coordinate _ (a := 0) (b := 1) (by norm_num) accel_contDiff hTime hSub
  refine lt_of_le_of_ne hle fun hEq => ?_
  have h := (properTime_eq_coordinate_iff _ (a := 0) (b := 1) (by norm_num) accel_contDiff
    hTime hSub).mp hEq 0 ⟨le_refl _, zero_le_one⟩
  rw [(accel_deriv 0).deriv] at h
  have h1 := congrFun h 1
  norm_num at h1

end Coelestis.SpecialRelativity
