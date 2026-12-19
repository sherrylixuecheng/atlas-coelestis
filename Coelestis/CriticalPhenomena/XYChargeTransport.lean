import Coelestis.CriticalPhenomena.XYPeriodicDerivative

/-!
# CP-22 · Exact Fourier recursion in the finite planar rotator

The derivative of a periodic sine times the Gibbs density integrates
to zero. A sine product splits into the two nearest charge shifts.
All bonds are retained in the same Gibbs law during the recursion.
-/

section

set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace Coelestis.CriticalPhenomena.XYFourier

variable {V E : Type*} [Fintype V] [DecidableEq V]

theorem phase_shift (q d : V → ℤ) (x : V → ℝ) :
    Real.cos (phase (q-d) x) - Real.cos (phase (q+d) x) =
      2 * Real.sin (phase q x) * Real.sin (phase d x) := by
  have hs : phase (q-d) x = phase q x - phase d x := by
    simp only [phase, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, mul_sub]
  have ha : phase (q+d) x = phase q x + phase d x := by
    simp only [phase, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, mul_add]
  rw [hs, ha, Real.cos_sub_cos]
  have midpoint : (phase q x - phase d x + (phase q x + phase d x)) / 2 = phase q x := by ring
  have halfGap : (phase q x - phase d x - (phase q x + phase d x)) / 2 = -phase d x := by ring
  rw [midpoint, halfGap, Real.sin_neg]
  ring

theorem moment_shift (s : Finset E) (D : E → V → ℤ) (β : ℝ) (q : V → ℤ) (i : V) :
    (q i : ℝ) * moment s D β q =
      β / 2 * ∑ e ∈ s, (D e i : ℝ) * (moment s D β (q-D e) - moment s D β (q+D e)) := by
  let R := fun (p : V → ℤ) (x : V → ℝ) => Real.cos (phase p x) * weight s D β x
  let S := fun e x => (D e i : ℝ) * (R (q-D e) x - R (q+D e) x)
  let F := fun x => Real.sin (phase q x) * weight s D β x
  let G := fun x => 2 * Real.pi * ((q i : ℝ) * R q x - β/2 * ∑ e ∈ s, S e x)
  have cr (p : V → ℤ) : Continuous (R p) := by unfold R weight phase; fun_prop
  have cs (e : E) : Continuous (S e) := continuous_const.mul ((cr _).sub (cr _))
  have cg : Continuous G := continuous_const.mul ((continuous_const.mul (cr q)).sub
    (continuous_const.mul (continuous_finsetSum _ fun e _ => cs e)))
  have hp (x : V → ℝ) : F (Function.update x i 1) = F (Function.update x i 0) := by
    have hs (p : V → ℤ) : phase p (Function.update x i 1) =
        phase p (Function.update x i 0) + (p i : ℝ) * (2 * Real.pi) := by
      rw [phase_update p x i 1, mul_one]
    simp only [F, weight, hs, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  have hd (x : V → ℝ) (t : ℝ) :
      HasDerivAt (fun u => F (Function.update x i u)) (G (Function.update x i t)) t := by
    have hsum := HasDerivAt.fun_sum (u := s) (fun e _ => (phase_deriv (D e) x i t).cos)
    refine ((phase_deriv q x i t).sin.mul (hsum.const_mul β).exp).congr_deriv ?_
    let y := Function.update x i t
    have he : (2 * Real.pi) * (∑ e ∈ s, S e y) =
        (-2 * Real.sin (phase q y) * weight s D β y) *
          ∑ e ∈ s, -Real.sin (phase (D e) y) * ((D e i : ℝ) * (2 * Real.pi)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      unfold S R
      rw [← sub_mul, phase_shift]
      ring
    unfold G
    rw [mul_sub, mul_left_comm (2 * Real.pi) (β / 2), he]
    unfold R weight y
    ring
  have scaledIntegral :
      (∫ x, G x ∂turns V) = 2 * Real.pi *
        ((q i : ℝ) * moment s D β q -
          β / 2 * ∑ e ∈ s, (D e i : ℝ) *
            (moment s D β (q - D e) - moment s D β (q + D e))) := by
    have continuousR p := turns_integrable (cr p)
    have continuousS e := turns_integrable (cs e)
    have totalS := integrable_finsetSum s fun e _ => continuousS e
    simp only [G, integral_const_mul, integral_sub ((continuousR q).const_mul _)
      (totalS.const_mul _)]
    congr 3
    rw [integral_finsetSum s (fun e _ => continuousS e)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [show S e = fun x => (D e i : ℝ) * (R (q - D e) x - R (q + D e) x) from rfl,
      integral_const_mul, integral_sub (continuousR _) (continuousR _)]
    rfl
  have scaledZero := periodic_derivative_zero i F G cg hd hp
  rw [scaledIntegral] at scaledZero
  exact sub_eq_zero.mp ((mul_eq_zero.mp scaledZero).resolve_left (by positivity))

end Coelestis.CriticalPhenomena.XYFourier

end
end

/-!
# CP-22 · High-temperature decay by integer charge transport

Test a charge against an integer height changing by at most one on
each bond. Every step of the exact moment recursion reduces the absolute
pairing by at most one. The incident charge budget controls branching,
uniformly in volume. This gives exponential decay for β times the budget
strictly below one, without identifying the critical temperature.
-/

set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace Coelestis.CriticalPhenomena.XYFourier

variable {V E : Type*} [Fintype V] [DecidableEq V]

def pairing (t : V → ℤ) (q : V → ℤ) : ℤ := ∑ i, q i * t i

theorem moment_decay (s : Finset E) (D : E → V → ℤ) (β B : ℝ) (hb : 0 ≤ β)
    (hB : 0 ≤ B) (deg : ∀ i, (∑ e ∈ s, |(D e i : ℝ)|) ≤ B)
    (t : V → ℤ) (step : ∀ e ∈ s, |pairing t (D e)| ≤ 1)
    (n : ℕ) (q : V → ℤ) (far : (n:ℤ) ≤ |pairing t q|) :
    |moment s D β q| ≤ (β * B)^n * ∫ x, weight s D β x ∂turns V := by
  let Z := ∫ x, weight s D β x ∂turns V
  have hZ : 0 ≤ Z := integral_nonneg fun _ => (Real.exp_pos _).le
  have oneStep (q : V → ℤ) (i : V) (hi : q i ≠ 0) (C : ℝ) (hC : 0 ≤ C)
      (h : ∀ e ∈ s, |moment s D β (q - D e)| ≤ C ∧ |moment s D β (q + D e)| ≤ C) :
      |moment s D β q| ≤ (β * B) * C := by
    have absCoeff : 1 ≤ |(q i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    have bondBound (e : E) (he : e ∈ s) :
        |(D e i : ℝ) * (moment s D β (q - D e) - moment s D β (q + D e))|
          ≤ |(D e i : ℝ)| * (2*C) := by
      rcases h e he with ⟨hminus, hplus⟩
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)
    have total := (Finset.abs_sum_le_sum_abs
      (fun e => (D e i : ℝ) * (moment s D β (q - D e) - moment s D β (q + D e))) s).trans
        (Finset.sum_le_sum bondBound)
    rw [← Finset.sum_mul] at total
    have total' := total.trans (mul_le_mul_of_nonneg_right (deg i) (by positivity))
    have recurrence := congrArg abs (moment_shift s D β q i)
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ β / 2 by positivity)] at recurrence
    calc
      _ ≤ |(q i : ℝ)| * |moment s D β q| :=
        le_mul_of_one_le_left (abs_nonneg _) absCoeff
      _ ≤ β / 2 * (B * (2*C)) :=
        recurrence.le.trans (mul_le_mul_of_nonneg_left total' (by positivity))
      _ = _ := by ring
  induction n generalizing q with
  | zero =>
    have density : Continuous (weight s D β) := by unfold weight phase; fun_prop
    have weightedCos : Continuous (fun x => Real.cos (phase q x) * weight s D β x) := by
      unfold weight phase
      fun_prop
    simpa only [moment, pow_zero, one_mul] using
      (abs_integral_le_integral_abs.trans
        (integral_mono (turns_integrable weightedCos).abs (turns_integrable density) fun x => by
          calc
            _ = |Real.cos (phase q x)| * weight s D β x := by
              rw [abs_mul, abs_of_nonneg (show 0 ≤ weight s D β x from (Real.exp_pos _).le)]
            _ ≤ 1 * weight s D β x :=
              mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (Real.exp_pos _).le
            _ = _ := one_mul _))
  | succ n ih =>
    obtain ⟨i, hi⟩ : ∃ i, q i ≠ 0 := by
      by_contra! allZero
      simp [pairing, allZero] at far
      omega
    apply (oneStep q i hi ((β * B)^n * Z) (by positivity) ?_).trans_eq
    · rw [pow_succ']
      ring
    · intro e he
      have minus : pairing t (q - D e) = pairing t q - pairing t (D e) := by
        simp only [pairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      have plus : pairing t (q + D e) = pairing t q + pairing t (D e) := by
        simp only [pairing, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      have tBound := step e he
      have lossMinus := abs_abs_sub_abs_le_abs_sub (pairing t q) (pairing t (q - D e))
      have lossPlus := abs_abs_sub_abs_le_abs_sub (pairing t q) (pairing t (q + D e))
      rw [minus, sub_sub_cancel] at lossMinus
      rw [plus, sub_add_eq_sub_sub, sub_self, zero_sub, abs_neg] at lossPlus
      have decreaseMinus := (le_abs_self _).trans lossMinus
      have decreasePlus := (le_abs_self _).trans lossPlus
      rw [← minus] at decreaseMinus
      rw [← plus] at decreasePlus
      exact ⟨ih _ (by omega), ih _ (by omega)⟩

end Coelestis.CriticalPhenomena.XYFourier
