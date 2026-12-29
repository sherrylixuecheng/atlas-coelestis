import Coelestis.Elasticity.DislocationPileUpExistence
import PhyslibAlpha.Mathematics.SpecialFunctions.Laguerre
import Mathlib.Algebra.Polynomial.Roots

/-!
# EA-13 · Laguerre characterization of the finite pile-up

For positive reciprocal coefficient A and applied driving stress τ, use
the existing strictly ordered discrete equilibrium with its first site
pinned. Removing the pinned factor and using distances 2τ(xᵢ−x₀)/A,
the monic position polynomial equals (−1)ⁿ n! times the generalized
Laguerre polynomial L_n^(1). The finite reciprocal force at each mobile
site yields the Laguerre differential relation there. The relation has
degree less than n and vanishes at n distinct sites, so it holds as a
polynomial identity. Its monic solution is unique, giving the equality
with the vendored polynomial.

The result describes the unique finite equilibrium and all its scaled
positive real roots. Selection of the count for a grain size and the
discrete-to-continuum limit remain separate.
-/

set_option autoImplicit false
open Polynomial

namespace Coelestis.Elasticity

/-- Dimensionless position of a mobile dislocation measured from the pin. -/
noncomputable def pileUpScaledPosition {n : ℕ} (x : Fin (n + 1) → ℝ) (A τ : ℝ) (i : Fin n) : ℝ :=
  (2 * τ / A) * (x i.succ - x 0)

/-- The monic polynomial of the scaled mobile coordinates. -/
noncomputable def pileUpPositionPolynomial {n : ℕ} (x : Fin (n + 1) → ℝ) (A τ : ℝ) :
    ℝ[X] :=
  ∏ i : Fin n, (X - C (pileUpScaledPosition x A τ i))

private noncomputable def laguerreOperator (n : ℕ) (P : ℝ[X]) : ℝ[X] :=
  X * P.derivative.derivative + (C 2 - X) * P.derivative + C (n : ℝ) * P

private lemma laguerreOperator_coeff (n : ℕ) (P : ℝ[X]) (m : ℕ) :
    (laguerreOperator n P).coeff m =
      ((m : ℝ) + 1) * ((m : ℝ) + 2) * P.coeff (m + 1) + ((n : ℝ) - (m : ℝ)) * P.coeff m := by
  cases m with
  | zero =>
      simp only [laguerreOperator, sub_mul, coeff_add, coeff_sub, coeff_X_mul_zero,
        coeff_C_mul, coeff_derivative, mul_one, Nat.cast_zero, zero_add,
        sub_zero, one_mul]
  | succ m =>
      simp only [laguerreOperator, sub_mul, coeff_add, coeff_sub, coeff_X_mul,
        coeff_C_mul, coeff_derivative, Nat.cast_succ]
      ring

private lemma laguerreOperator_sub (n : ℕ) (P Q : ℝ[X]) :
    laguerreOperator n (P - Q) = laguerreOperator n P - laguerreOperator n Q := by
  simp only [laguerreOperator, derivative_sub]
  ring

private lemma scaled_mobile_pos {n : ℕ} {x : Fin (n + 1) → ℝ} {A τ : ℝ}
    (hA : 0 < A) (hτ : 0 < τ) (hx : StrictMono x) (i : Fin n) :
    0 < pileUpScaledPosition x A τ i := by
  exact mul_pos (by positivity) (sub_pos.mpr (hx (Fin.succ_pos i)))

private lemma scaled_mobile_injective {n : ℕ} {x : Fin (n + 1) → ℝ} {A τ : ℝ}
    (hA : 0 < A) (hτ : 0 < τ) (hx : StrictMono x) :
    Function.Injective (pileUpScaledPosition x A τ : Fin n → ℝ) := by
  apply StrictMono.injective
  intro i j hij
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right (hx (Fin.succ_lt_succ_iff.mpr hij)) _) (by positivity)

private lemma scaled_mobile_balance {n : ℕ} {x : Fin (n + 1) → ℝ} {A τ : ℝ}
    (hA : 0 < A) (hτ : 0 < τ)
    (hbal : ∀ i : Fin (n + 1), i ≠ 0 → discretePileUpDrive x A τ i = 0) (i : Fin n) :
    1 / pileUpScaledPosition x A τ i +
      (∑ j : Fin n, 1 / (pileUpScaledPosition x A τ i - pileUpScaledPosition x A τ j)) =
      (1 : ℝ) / 2 := by
  have hb := sub_eq_zero.mp (hbal i.succ (Fin.succ_ne_zero i))
  change τ = ∑ j : Fin (n + 1), A / (x i.succ - x j) at hb
  rw [Fin.sum_univ_succ] at hb
  let b (j : Fin (n + 1)) : ℝ := 1 / ((2 * τ / A) * (x i.succ - x j))
  have hk (j : Fin (n + 1)) : A / (x i.succ - x j) = (2 * τ) * b j := by
    by_cases hj : x i.succ = x j
    · simp [b, hj]
    · unfold b
      field_simp [hA.ne', hτ.ne', sub_ne_zero.mpr hj]
  simp_rw [hk] at hb
  rw [← Finset.mul_sum, ← mul_add] at hb
  have hsum : b 0 + ∑ j : Fin n, b j.succ = (1 : ℝ) / 2 := by
    apply (mul_left_cancel₀ (show 2 * τ ≠ 0 by positivity))
    rw [← hb]
    ring
  have hd (j : Fin n) : pileUpScaledPosition x A τ i - pileUpScaledPosition x A τ j =
      (2 * τ / A) * (x i.succ - x j.succ) := by unfold pileUpScaledPosition; ring
  simp_rw [hd]
  exact hsum

private lemma product_derivative_at_root {n : ℕ} (y : Fin n → ℝ) (hy : Function.Injective y)
    (i : Fin n) :
    let P : ℝ[X] := ∏ j : Fin n, (X - C (y j))
    P.derivative.derivative.eval (y i) =
      2 * P.derivative.eval (y i) * (∑ j : Fin n, 1 / (y i - y j)) := by
  classical
  let f (j : Fin n) : ℝ[X] := X - C (y j)
  let S := Finset.univ.erase i
  let R : ℝ[X] := ∏ j ∈ S, f j
  have hP : (∏ j : Fin n, (X - C (y j))) = f i * R :=
    (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)).symm
  have hfder (j) : (f j).derivative = 1 := by simp [f]
  have hfeval : (f i).eval (y i) = 0 := by simp [f]
  dsimp only
  rw [hP]
  have hP' : ((f i * R).derivative).eval (y i) = R.eval (y i) := by
    simp [derivative_mul, hfder, hfeval]
  have hP'' : ((f i * R).derivative.derivative).eval (y i) =
      2 * R.derivative.eval (y i) := by
    simp only [derivative_mul, hfder, one_mul, derivative_add, eval_add, eval_mul, hfeval,
      zero_mul, add_zero]
    ring
  have hterm (j : Fin n) (hj : j ∈ S) :
      (∏ k ∈ S.erase j, f k).eval (y i) = R.eval (y i) * (1 / (y i - y j)) := by
    have hne : y i - y j ≠ 0 := sub_ne_zero.mpr
      (fun h => (Finset.mem_erase.mp hj).1 (hy h).symm)
    rw [← show ((∏ k ∈ S.erase j, f k) * f j).eval (y i) = R.eval (y i) by
      rw [Finset.prod_erase_mul _ _ hj]]
    rw [eval_mul, show (f j).eval (y i) = y i - y j by simp [f]]
    field_simp [hne]
  have hR : R.derivative.eval (y i) = R.eval (y i) * (∑ j : Fin n, 1 / (y i - y j)) := by
    have hsum : (∑ j ∈ S, 1 / (y i - y j)) = ∑ j : Fin n, 1 / (y i - y j) := by
      simpa [S] using (Finset.sum_erase_add Finset.univ (fun j : Fin n => 1 / (y i - y j))
        (Finset.mem_univ i))
    rw [← hsum, Finset.mul_sum]
    conv_lhs => change ((∏ j ∈ S, f j).derivative).eval (y i)
    rw [derivative_prod_finset, eval_finsetSum]
    simp only [hfder, mul_one]
    exact Finset.sum_congr rfl hterm
  rw [hP', hP'', hR]
  ring

private lemma laguerreOperator_eq_zero_of_positions {n : ℕ} (x : Fin (n + 1) → ℝ) (A τ : ℝ)
    (hA : 0 < A) (hτ : 0 < τ) (hx : StrictMono x)
    (hbal : ∀ i : Fin (n + 1), i ≠ 0 → discretePileUpDrive x A τ i = 0) :
    laguerreOperator n (pileUpPositionPolynomial x A τ) = 0 := by
  let y : Fin n → ℝ := pileUpScaledPosition x A τ
  let P := pileUpPositionPolynomial x A τ
  have hy := scaled_mobile_injective hA hτ hx
  have hpdeg : P.natDegree = n := by
    unfold P pileUpPositionPolynomial
    rw [natDegree_prod_of_monic Finset.univ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have hroot (i : Fin n) : P.eval (y i) = 0 := by
    unfold P pileUpPositionPolynomial
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [y]
  have hres (i : Fin n) : (laguerreOperator n P).eval (y i) = 0 := by
    have hpos : 0 < y i := scaled_mobile_pos hA hτ hx i
    have hb : 1 / y i + (∑ j, 1 / (y i - y j)) = (1 : ℝ) / 2 :=
      scaled_mobile_balance hA hτ hbal i
    have hbalance : 2 * y i * (∑ j, 1 / (y i - y j)) + (2 - y i) = 0 := by
      rw [show (∑ j, 1 / (y i - y j)) = 1 / 2 - 1 / y i by linarith only [hb]]
      field_simp [hpos.ne']
      ring
    have hp'' : P.derivative.derivative.eval (y i) =
        2 * P.derivative.eval (y i) * (∑ j, 1 / (y i - y j)) :=
      product_derivative_at_root y hy i
    simp only [laguerreOperator, eval_add, eval_mul, eval_sub, eval_X, eval_C, hroot i,
      hp'', mul_zero, add_zero]
    calc
      _ = P.derivative.eval (y i) * (2 * y i * (∑ j, 1 / (y i - y j)) + (2 - y i)) := by ring
      _ = _ := by rw [hbalance, mul_zero]
  have hvanish (m : ℕ) (hm : n ≤ m) : (laguerreOperator n P).coeff m = 0 := by
    have hadd : P.coeff (m + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [laguerreOperator_coeff, hadd, mul_zero, zero_add]
    rcases eq_or_lt_of_le hm with rfl | hlt
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (hpdeg.trans_lt hlt), mul_zero]
  by_contra hn
  have hdeg : (laguerreOperator n P).natDegree < n := by
    by_contra! h
    have hv := hvanish _ h
    exact (leadingCoeff_ne_zero.mpr hn) hv
  exact hn (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hy hres (by simpa using hdeg))

private lemma monic_laguerre_coeff (n k : ℕ) (hk : n ≤ k) :
    (C ((-1 : ℝ) ^ n * (n.factorial : ℝ)) * PhyslibAlpha.laguerre n 1).coeff k =
      if k = n then 1 else 0 := by
  rw [coeff_C_mul, PhyslibAlpha.laguerre, finsetSum_coeff]
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [Finset.sum_eq_single n]
    · have hfn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      simp only [coeff_C_mul_X_pow, ite_true, PhyslibAlpha.laguerreCoeff, Nat.sub_self,
        Nat.choose_zero_right, Nat.cast_one, mul_one]
      calc
        _ = (-1 : ℝ) ^ n * (-1 : ℝ) ^ n := by field_simp [hfn]
        _ = _ := by rw [← mul_pow]; norm_num
    · intro j _ hj
      simp [coeff_C_mul_X_pow, hj, Ne.symm hj]
    · simp
  · rw [ite_eq_right hlt.ne']
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro j hj
    have hne : j ≠ k := by have h := Finset.mem_range.mp hj; omega
    simp [coeff_C_mul_X_pow, hne, Ne.symm hne]

private lemma laguerreOperator_monic_vendor (n : ℕ) :
    laguerreOperator n (C ((-1 : ℝ) ^ n * (n.factorial : ℝ)) * PhyslibAlpha.laguerre n 1) = 0 := by
  apply Polynomial.funext
  intro z
  have h := PhyslibAlpha.laguerre_ode (N := n) (α := 1) z
  norm_num at h
  simp only [laguerreOperator, derivative_C_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C,
    eval_zero]
  linear_combination ((-1 : ℝ) ^ n * (n.factorial : ℝ)) * h

private lemma laguerreOperator_unique_lower (n : ℕ) (P Q : ℝ[X])
    (hP : laguerreOperator n P = 0) (hQ : laguerreOperator n Q = 0)
    (hcoeff : ∀ m : ℕ, n ≤ m → P.coeff m = Q.coeff m) : P = Q := by
  let R := P - Q
  have hR : laguerreOperator n R = 0 := by
    dsimp only [R]
    rw [laguerreOperator_sub, hP, hQ, sub_zero]
  have hz : R = 0 := by
    by_contra hne
    let m := R.natDegree
    have hlead : R.coeff m ≠ 0 := leadingCoeff_ne_zero.mpr hne
    have hm : m < n := by
      by_contra! hn
      exact hlead (sub_eq_zero.mpr (hcoeff m hn))
    have htop : R.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self m)
    have hv := congrArg (fun q : ℝ[X] => q.coeff m) hR
    rw [laguerreOperator_coeff, htop, coeff_zero, mul_zero, zero_add] at hv
    have hnm : (m : ℝ) < (n : ℝ) := by exact_mod_cast hm
    exact hlead ((mul_eq_zero.mp hv).resolve_left (sub_pos.mpr hnm).ne')
  exact sub_eq_zero.mp hz

/-- The actual finite equilibrium position polynomial is the monic normalization
of the generalized Laguerre polynomial with parameter 1. -/
theorem discretePileUp_position_polynomial_laguerre {n : ℕ} (x : Fin (n + 1) → ℝ) (A τ : ℝ)
    (hA : 0 < A) (hτ : 0 < τ) (hx : StrictMono x)
    (hbal : ∀ i : Fin (n + 1), i ≠ 0 → discretePileUpDrive x A τ i = 0) :
    pileUpPositionPolynomial x A τ =
      C ((-1 : ℝ) ^ n * (n.factorial : ℝ)) * PhyslibAlpha.laguerre n 1 := by
  let P := pileUpPositionPolynomial x A τ
  let Q := C ((-1 : ℝ) ^ n * (n.factorial : ℝ)) * PhyslibAlpha.laguerre n 1
  have hmonic : P.Monic := monic_prod_X_sub_C _ _
  have hdeg : P.natDegree = n := by
    unfold P pileUpPositionPolynomial
    rw [natDegree_prod_of_monic Finset.univ _ (fun _ _ => monic_X_sub_C _)]
    simp
  apply laguerreOperator_unique_lower n P Q
    (laguerreOperator_eq_zero_of_positions x A τ hA hτ hx hbal) (laguerreOperator_monic_vendor n)
  intro m hm
  rw [show Q.coeff m = _ from monic_laguerre_coeff n m hm]
  rcases eq_or_lt_of_le hm with rfl | hlt
  · simpa only [ite_true, ← hdeg] using (show P.coeff P.natDegree = 1 from hmonic)
  · rw [ite_eq_right hlt.ne']
    exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hlt)

/-- The unique finite equilibrium has all the real roots of L_n^(1) as its
scaled mobile positions, and each such root is positive. -/
theorem discretePileUp_laguerre_roots_existsUnique (n : ℕ) (p A τ : ℝ)
    (hA : 0 < A) (hτ : 0 < τ) :
    ∃! x : Fin (n + 1) → ℝ,
      x 0 = p ∧ StrictMono x ∧
        (∀ i : Fin (n + 1), i ≠ 0 → discretePileUpDrive x A τ i = 0) ∧
        ∀ z : ℝ, (PhyslibAlpha.laguerre n 1).eval z = 0 ↔
          0 < z ∧ ∃ i : Fin n, z = pileUpScaledPosition x A τ i := by
  obtain ⟨x, ⟨hpin, hx, hbal⟩, huniq⟩ := discretePileUp_equilibrium_existsUnique n p A τ hA hτ
  refine ⟨x, ⟨hpin, hx, hbal, ?_⟩, fun w hw => huniq w ⟨hw.1, hw.2.1, hw.2.2.1⟩⟩
  intro z
  have h := congrArg (Polynomial.eval z)
    (discretePileUp_position_polynomial_laguerre x A τ hA hτ hx hbal)
  simp only [pileUpPositionPolynomial, eval_prod, eval_sub, eval_X, eval_C, eval_mul] at h
  have hs : (-1 : ℝ) ^ n * (n.factorial : ℝ) ≠ 0 := by positivity
  have hzero : (PhyslibAlpha.laguerre n 1).eval z = 0 ↔
      (∏ i : Fin n, (z - pileUpScaledPosition x A τ i)) = 0 := by
    rw [h, mul_eq_zero]
    exact (or_iff_right hs).symm
  rw [hzero, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, _, hi⟩
    have he := sub_eq_zero.mp hi
    exact ⟨he ▸ scaled_mobile_pos hA hτ hx i, i, he⟩
  · rintro ⟨_, i, rfl⟩
    exact ⟨i, Finset.mem_univ i, sub_self _⟩

end Coelestis.Elasticity
