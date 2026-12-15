-- Atlas Coelestis compatibility port: updated one Mathlib polynomial lemma name.
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

noncomputable section
namespace PC621Identity
open PowerSeries
abbrev S := PowerSeries ℚ
def b (m : ℕ) (a : S) : S := subst a (binomialSeries ℚ ((m : ℚ)/2))

theorem square_b (m : ℕ) (a : S) (h : constantCoeff a = 0) :
    b m a ^ 2 = (1+a)^m := by
  have ha : HasSubst a := by
    change IsNilpotent (constantCoeff a)
    simp [h]
  let F : S →ₐ[ℚ] S := substAlgHom ha
  rw [b, ← coe_substAlgHom ha]
  change (F (binomialSeries ℚ ((m : ℚ)/2)))^2 = _
  rw [← map_pow]
  have hid : (binomialSeries ℚ ((m : ℚ)/2))^2 = (1 + (X : S))^m := by
    rw [pow_two, ← binomialSeries_add, show (m : ℚ)/2 + m/2 = m by ring, binomialSeries_nat]
  rw [hid, map_pow, map_add, map_one]
  rw [show F X = a from substAlgHom_X ha]

theorem constant_b (m : ℕ) (a : S) (h : constantCoeff a = 0) :
    constantCoeff (b m a) = 1 := by
  have ha : HasSubst a := by
    change IsNilpotent (constantCoeff a)
    simp [h]
  let F : S →ₐ[ℚ] S := substAlgHom ha
  have hx : X ∣ (binomialSeries ℚ ((m : ℚ)/2) - 1 : S) := by
    apply X_dvd_iff.mpr
    simp
  obtain ⟨s, hs⟩ := hx
  have H := congrArg (fun q : S => constantCoeff (F q)) hs
  rw [b, ← coe_substAlgHom ha]
  change constantCoeff (F (binomialSeries ℚ ((m : ℚ)/2))) = 1
  apply sub_eq_zero.mp
  simpa [map_sub, map_mul, show F X = a from substAlgHom_X ha, h] using H

theorem eq_normalized {a b : S} (ha : constantCoeff a = 1)
    (hb : constantCoeff b = 1) (hs : a^2=b^2) : a=b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with eq | he
  · exact eq
  · have H := congrArg constantCoeff he
    simp [ha, hb] at H
    norm_num at H

/-- The factor left after completing the square in the binomial product. -/
def unitY (x : ℚ) : S := 1 + X * C (1+x)
def arg (x : ℚ) : S := X * (C x ^ 2 * (unitY x)⁻¹ ^ 2)

theorem cc_unitY (x : ℚ) : constantCoeff (unitY x) = 1 := by simp [unitY]
theorem cc_arg (x : ℚ) : constantCoeff (arg x) = 0 := by simp [arg]

theorem normalized_product (m : ℕ) (x : ℚ) :
    b m (X * C (1+x)^2) * b m X =
      unitY x ^ m * b m (arg x) := by
  have ha : constantCoeff (X * C (1+x)^2 : S) = 0 := by simp
  have hb : constantCoeff (X : S) = 0 := by simp
  apply eq_normalized
  · rw [map_mul, constant_b _ _ ha, constant_b _ _ hb, one_mul]
  · simp [cc_unitY, constant_b _ _ (cc_arg x)]
  · simp only [mul_pow, square_b _ _ ha, square_b _ _ hb, square_b _ _ (cc_arg x)]
    rw [← pow_mul, Nat.mul_comm m 2, pow_mul, ← mul_pow, ← mul_pow]
    apply congrArg (fun q : S => q^m)
    have hunit := PowerSeries.mul_inv_cancel (unitY x) (by simp [cc_unitY])
    have hcancel : unitY x ^ 2 * ((unitY x)⁻¹)^2 = 1 := by rw [← mul_pow, hunit, one_pow]
    calc
      _ = unitY x ^ 2 + X * C x ^ 2 := by simp only [unitY, map_add, map_one]; ring
      _ = unitY x ^ 2 * (1 + arg x) := by
        unfold arg
        linear_combination -(X * C x ^ 2) * hcancel

theorem convolution_transform (m l : ℕ) (x : ℚ) :
    C (1+x)^l *
      ((C (1+x) * (1+X) - (1+X*C (1+x)^2)) *
        (b m (X * C (1+x)^2) * b m X)) =
    C (1+x)^l * C x * (1-X*C (1+x)) * unitY x ^ m * b m (arg x) := by
  rw [normalized_product]
  simp only [map_add, map_one]
  ring

theorem coeff_b_mul (m t : ℕ) (g v : S) :
    coeff t (g * b m (X*v)) =
    ∑ j ∈ Finset.range (t+1),
      coeff t (g * (C (Ring.choose ((m : ℚ)/2) j) * (X*v)^j)) := by
  let f : S := binomialSeries ℚ ((m : ℚ)/2)
  have h : HasSubst ((X:S)*v) := by
    change IsNilpotent (constantCoeff (X*v))
    simp
  let F : S →ₐ[ℚ] S := substAlgHom h
  have H := congrArg (fun q : S => coeff t (g * F q))
    (eq_X_pow_mul_shift_add_trunc (t+1) f)
  have hzero (s : S) : coeff t (g * ((X*v)^(t+1)*s)) = 0 := by
    rw [show g*((X*v)^(t+1)*s) = X^(t+1)*(g*v^(t+1)*s) by ring,
      coeff_X_pow_mul', if_neg (by omega)]
  have heval : F ((trunc (t+1) f : Polynomial ℚ) : S) =
      ∑ j ∈ Finset.range (t+1), C (Ring.choose ((m:ℚ)/2) j) * (X*v)^j := by
    rw [show F ((trunc (t+1) f : Polynomial ℚ) : S) = _ from substAlgHom_coe h _,
      Polynomial.aeval_def, eval₂_trunc_eq_sum_range]
    simp [f]
  rw [b, ← coe_substAlgHom h]
  change coeff t (g * F f) = _
  simpa only [map_add, map_mul, map_pow, show F X = X*v from substAlgHom_X h,
    mul_add, hzero, zero_add, heval, Finset.mul_sum, map_sum] using H

theorem cancelled (m j : ℕ) (h : 2*j ≤ m) (x : ℚ) :
    unitY x ^ m * (((unitY x)⁻¹)^2)^j = unitY x ^ (m-2*j) := by
  have hu := PowerSeries.mul_inv_cancel (unitY x) (by simp [cc_unitY])
  calc
    _ = unitY x ^ (m-2*j) * (unitY x * (unitY x)⁻¹)^(2*j) := by
      nth_rw 1 [← Nat.sub_add_cancel h]
      rw [pow_add, mul_pow, ← pow_mul]
      ring
    _ = _ := by rw [hu, one_pow, mul_one]

theorem b_linear (m : ℕ) (r : ℚ) :
    b m (X*C r) = rescale r (binomialSeries ℚ ((m:ℚ)/2)) := by
  apply eq_normalized
  · apply constant_b
    simp
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, binomialSeries_coeff]
    simp
  · rw [square_b _ _ (by simp), ← map_pow, pow_two, ← binomialSeries_add,
      show (m:ℚ)/2 + m/2 = m by ring, binomialSeries_nat, map_pow, map_add, map_one, rescale_X]
    rw [mul_comm X]

theorem coeff_linear (m k : ℕ) (r : ℚ) :
    coeff k (b m (X*C r)) = r^k * Ring.choose ((m:ℚ)/2) k := by
  simp [b_linear, coeff_rescale]

theorem b_succ (m : ℕ) (a : S) (h : constantCoeff a = 0) :
    b (m+2) a = (1+a)*b m a := by
  apply eq_normalized
  · exact constant_b _ _ h
  · rw [map_mul, constant_b _ _ h, map_add, h]; simp
  · rw [mul_pow, square_b _ _ h, square_b _ _ h, pow_add, mul_comm]

def lhs (m l : ℕ) (x : ℚ) : S :=
  C (1+x)^l * (C (1+x) * (b m (X*C (1+x)^2) * b (m+2) X) -
    (b (m+2) (X*C (1+x)^2) * b m X))

theorem lhs_transform (m l : ℕ) (x : ℚ) :
    lhs m l x = C (1+x)^l * C x * (1-X*C (1+x)) *
      unitY x ^ m * b m (arg x) := by
  rw [← convolution_transform]
  unfold lhs
  rw [b_succ m X (by simp), b_succ m _ (by simp)]
  ring

def gap (M : ℕ) : ℕ → ℚ
  | 0 => M.choose 0
  | h+1 => (M.choose (h+1) : ℚ) - M.choose h

theorem coeff_unitKernel (M h : ℕ) (x : ℚ) :
    coeff h ((1-X*C (1+x)) * unitY x ^ M) = (1+x)^h * gap M h := by
  have H (k : ℕ) : coeff k ((1+(X:S))^M) = (M.choose k : ℚ) := by
    rw [← binomialSeries_nat (R := ℚ), binomialSeries_coeff, Ring.choose_natCast]
    simp
  rw [show (1-X*C (1+x)) * unitY x ^ M =
      rescale (1+x) ((1-X)*(1+X)^M) by
        simp only [map_mul, map_one, map_sub, map_pow, map_add, rescale_X, unitY]
        ring,
      coeff_rescale, sub_mul, one_mul, map_sub]
  cases h with
  | zero => simp [gap, H]
  | succ h =>
    rw [show (X:S)*(1+X)^M = X^1*(1+X)^M by rw [pow_one],
      coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel, H, H]
    rfl

theorem explicitRHS (m l t : ℕ) (ht : 2*t ≤ m) (x : ℚ) :
    coeff t (lhs m l x) =
    ∑ j ∈ Finset.range (t+1),
      Ring.choose ((m:ℚ)/2) j * x^(2*j+1) *
        (1+x)^(l+t-j) * gap (m-2*j) (t-j) := by
  rw [lhs_transform, arg, coeff_b_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjt : j ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hc := cancelled m j (by omega) x
  let w := Ring.choose ((m:ℚ)/2) j
  have rearr :
      C (1+x)^l*C x*(1-X*C (1+x))*unitY x^m *
        (C w * (X*(C x^2*((unitY x)⁻¹)^2))^j) =
      X^j * (C ((1+x)^l * x * w * (x^2)^j) *
        ((1-X*C (1+x))*unitY x^(m-2*j))) := by
    simp only [map_mul, map_pow, mul_pow]
    rw [← hc]
    ring
  rw [rearr, coeff_X_pow_mul', if_pos hjt, coeff_C_mul, coeff_unitKernel]
  rw [show l+t-j = l+(t-j) by omega, pow_add, pow_add, pow_one, pow_mul]
  dsimp [w]
  ring

theorem coeff_pair (m n t : ℕ) (r s : ℚ) :
    coeff t (b m (X*C r) * b n (X*C s)) =
      ∑ k ∈ Finset.range (t+1),
        (r^k * Ring.choose ((m:ℚ)/2) k) *
        (s^(t-k) * Ring.choose ((n:ℚ)/2) (t-k)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_linear]

theorem explicitLHS (m l t : ℕ) (x : ℚ) :
    coeff t (lhs m l x) =
    ∑ k ∈ Finset.range (t+1),
      Ring.choose ((m:ℚ)/2) k * Ring.choose ((m:ℚ)/2+1) (t-k) *
       ((1+x)^(l+1+2*k) - (1+x)^(l+2*(t-k))) := by
  unfold lhs
  rw [← map_pow, coeff_C_mul, map_sub, coeff_C_mul,
      mul_comm (b (m+2) _) (b m X)]
  simp only [← map_pow]
  conv_lhs => rw [show (X:S) = X*C 1 by simp]
  simp only [mul_assoc, map_one, mul_one]
  have H := coeff_pair m (m+2) t ((1+x)^2) 1
  have K := coeff_pair m (m+2) t 1 ((1+x)^2)
  simp only [map_one, mul_one, one_pow, one_mul] at H K
  rw [H, K, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show ((↑(m+2):ℚ)/2) = (m:ℚ)/2+1 by push_cast; ring]
  simp only [pow_add, pow_one, pow_mul]
  ring

noncomputable def convolution (m l t : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (t+1),
    Polynomial.C (Ring.choose ((m:ℚ)/2) k * Ring.choose ((m:ℚ)/2+1) (t-k)) *
      ((1+Polynomial.X)^(l+1+2*k) - (1+Polynomial.X)^(l+2*(t-k)))

noncomputable def positiveForm (m l t : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (t+1),
    Polynomial.C (Ring.choose ((m:ℚ)/2) j * gap (m-2*j) (t-j)) *
      (Polynomial.X^(2*j+1) * (1+Polynomial.X)^(l+t-j))

theorem polynomial_identity (m l t : ℕ) (ht : 2*t ≤ m) :
    convolution m l t = positiveForm m l t := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_univ.mono
  intro x _
  change Polynomial.eval x _ = Polynomial.eval x _
  simp only [convolution, positiveForm, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_C]
  rw [← explicitLHS, explicitRHS m l t ht]
  apply Finset.sum_congr rfl
  intro j hj
  ring

#print axioms polynomial_identity
end PC621Identity
