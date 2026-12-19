import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exponential decay from a Simon–Lieb finite-size bound (CP-45)

At each center, a finite boundary has nonnegative weights totaling at most q < 1.
The pair function is bounded above by 1 and, beyond distance R, is bounded by
the weighted sum over that boundary. Each boundary site is at distance at
most R from the center. Iterating the assumed bound gives a factor q for
each full block of length R, by the triangle inequality.

This is the iteration step of the Simon–Lieb finite-size criterion. The
construction of the Ising Gibbs correlations and proof of their cut
inequality are outside its scope.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.CriticalPhenomena

variable {V : Type*} (distance : V → V → ℕ) (corr : V → V → ℝ)
  (boundary : V → Finset V) (weight : V → V → ℝ) (R : ℕ) (q : ℝ)

/-- Each full block of distance supplies one factor of the boundary mass bound. -/
theorem simonLieb_le_pow
    (hTriangle : ∀ x z y, distance x y ≤ distance x z + distance z y)
    (hRange : ∀ x z, z ∈ boundary x → distance x z ≤ R)
    (hWeight : ∀ x z, z ∈ boundary x → 0 ≤ weight x z)
    (hMass : ∀ x, (∑ z ∈ boundary x, weight x z) ≤ q)
    (hUpper : ∀ x y, corr x y ≤ 1)
    (hCut : ∀ x y, R ≤ distance x y →
      corr x y ≤ ∑ z ∈ boundary x, weight x z * corr z y)
    (n : ℕ) (x y : V) (hDistance : n * R ≤ distance x y) :
    corr x y ≤ q ^ n := by
  induction n generalizing x with
  | zero => simpa only [pow_zero] using hUpper x y
  | succ n ih =>
      have hq : 0 ≤ q := (Finset.sum_nonneg fun z hz => hWeight x z hz).trans (hMass x)
      rw [Nat.succ_mul] at hDistance
      calc
        corr x y ≤ ∑ z ∈ boundary x, weight x z * corr z y :=
          hCut x y (by omega)
        _ ≤ ∑ z ∈ boundary x, weight x z * q ^ n := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hHop := hRange x z hz
          have hTri := hTriangle x z y
          exact mul_le_mul_of_nonneg_left (ih z (by omega)) (hWeight x z hz)
        _ = (∑ z ∈ boundary x, weight x z) * q ^ n :=
          (Finset.sum_mul ..).symm
        _ ≤ q * q ^ n := mul_le_mul_of_nonneg_right (hMass x) (pow_nonneg hq _)
        _ = q ^ (n + 1) := (pow_succ' q n).symm

/-- A positive boundary mass bound below one gives rate `-log q / R`
and prefactor `1 / q`. -/
theorem simonLieb_le_exp
    (hR : 0 < R) (hq : 0 < q) (hqOne : q < 1)
    (hTriangle : ∀ x z y, distance x y ≤ distance x z + distance z y)
    (hRange : ∀ x z, z ∈ boundary x → distance x z ≤ R)
    (hWeight : ∀ x z, z ∈ boundary x → 0 ≤ weight x z)
    (hMass : ∀ x, (∑ z ∈ boundary x, weight x z) ≤ q)
    (hUpper : ∀ x y, corr x y ≤ 1)
    (hCut : ∀ x y, R ≤ distance x y →
      corr x y ≤ ∑ z ∈ boundary x, weight x z * corr z y)
    (x y : V) :
    corr x y ≤ Real.exp (((distance x y : ℝ) / (R : ℝ) - 1) * Real.log q) := by
  let n := distance x y / R
  have hFloor : n * R ≤ distance x y := Nat.div_mul_le_self _ _
  have hRem := Nat.mod_lt (distance x y) hR
  have hDiv := Nat.mod_add_div (distance x y) R
  have hNext : distance x y ≤ (n + 1) * R := by
    rw [Nat.succ_mul]
    dsimp [n]
    rw [Nat.mul_comm (distance x y / R) R]
    omega
  have hRReal : 0 < (R : ℝ) := by exact_mod_cast hR
  have hNextReal : (distance x y : ℝ) ≤ ((n : ℝ) + 1) * (R : ℝ) := by
    exact_mod_cast hNext
  have hExponent : (distance x y : ℝ) / (R : ℝ) - 1 ≤ (n : ℝ) := by
    have h := (div_le_iff₀ hRReal).2 hNextReal
    linarith
  calc
    corr x y ≤ q ^ n :=
      simonLieb_le_pow distance corr boundary weight R q hTriangle hRange hWeight
        hMass hUpper hCut n x y hFloor
    _ = Real.exp ((n : ℝ) * Real.log q) := by
      rw [Real.exp_natCast_mul, Real.exp_log hq]
    _ ≤ Real.exp (((distance x y : ℝ) / (R : ℝ) - 1) * Real.log q) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_right hExponent (Real.log_neg hq hqOne).le)

end Coelestis.CriticalPhenomena
