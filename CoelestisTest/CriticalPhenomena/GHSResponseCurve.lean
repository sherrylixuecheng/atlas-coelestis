import Coelestis.CriticalPhenomena.GHSResponseCurve

open Coelestis.CriticalPhenomena

example : ConcaveOn ℝ (Set.Ici 0)
    (fun t : ℝ => ghsMean (fun _ : Unit => 0) (fun _ => 1) t (fun _ => 2)) := by
  apply ghs_concave_of_third_nonpos
  intro t _
  unfold ghsThird ghsMean
  simp only [Fintype.sum_unique, zero_add, mul_one, one_mul]
  field_simp [Real.exp_ne_zero t] <;> norm_num

/-! Two-state Ising spin, `Ω = Bool`, `σ = ±1`, no a priori weight: the mean magnetization in
field `t` is `tanh t`, and `ghs_mean_hasDerivAt` gives the susceptibility `1 − tanh² t`. -/

/-- The Ising spin `σ(true) = 1`, `σ(false) = −1`. -/
private noncomputable def isingSpin (b : Bool) : ℝ := if b then 1 else -1

private lemma ghsMean_spin (t : ℝ) :
    ghsMean (fun _ : Bool => 0) isingSpin t isingSpin = Real.tanh t := by
  simp only [ghsMean, Fintype.sum_bool, isingSpin, if_true, if_false, Bool.false_eq_true]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp (0 + t * 1) = Real.exp t := by ring_nf
  have h2 : Real.exp (0 + t * -1) = Real.exp (-t) := by ring_nf
  rw [h1, h2]
  have hpos : 0 < Real.exp t + Real.exp (-t) := by positivity
  field_simp
  ring

private lemma ghsMean_spin_sq (t : ℝ) :
    ghsMean (fun _ : Bool => 0) isingSpin t (fun s => isingSpin s * isingSpin s) = 1 := by
  simp only [ghsMean, Fintype.sum_bool, isingSpin, if_true, if_false, Bool.false_eq_true]
  have hpos : 0 < Real.exp (0 + t * 1) + Real.exp (0 + t * -1) := by positivity
  field_simp

example (t : ℝ) :
    HasDerivAt (fun v => ghsMean (fun _ : Bool => 0) isingSpin v isingSpin)
      (1 - Real.tanh t ^ 2) t := by
  have h := ghs_mean_hasDerivAt (fun _ : Bool => 0) isingSpin isingSpin t
  rw [ghsMean_spin_sq, ghsMean_spin] at h
  convert h using 1
  ring
