import Mathlib

/-!
# CM-14 · Quadratic recurrence with growing small-divisor losses

For a Newton scheme on strips with geometrically decreasing width losses,
suppose each step costs at most C B^n in the quadratic residual estimate.
Rescaling by C B^(n+1) reduces the majorant to repeated squaring. A
separate correction estimate of the same growth gives absolutely
summable changes. This supplies cumulative numerical control once the
nonlinear analytic step estimates have been obtained.
-/

set_option autoImplicit false
namespace Coelestis.ClassicalMechanics

/-- Rescale the residual so that the iteration is bounded by repeated squaring. -/
theorem kam_quadratic_majorant (e : ℕ → ℝ) (C B q : ℝ)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hq : 0 ≤ q) (he : ∀ n, 0 ≤ e n)
    (hInitial : C * B * e 0 ≤ q)
    (hStep : ∀ n, e (n + 1) ≤ C * B ^ n * (e n) ^ 2) (n : ℕ) :
    C * B ^ (n + 1) * e n ≤ q ^ (2 ^ n : ℕ) := by
  induction n with
  | zero => simpa using hInitial
  | succ n ih =>
    calc
      C * B ^ (n + 1 + 1) * e (n + 1) ≤
          C * B ^ (n + 1 + 1) * (C * B ^ n * (e n) ^ 2) :=
        mul_le_mul_of_nonneg_left (hStep n) (by positivity)
      _ = (C * B ^ (n + 1) * e n) ^ 2 := by
        rw [pow_succ B (n + 1), pow_succ B n]
        ring
      _ ≤ (q ^ (2 ^ n : ℕ)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (mul_nonneg hC (pow_nonneg hB _)) (he n)) ih _
      _ = q ^ (2 ^ (n + 1) : ℕ) := by rw [← pow_mul, pow_succ]

/-- A correction with the same geometric loss is absolutely summable. -/
theorem kam_summable_newton_corrections (e d : ℕ → ℝ) (C B q D : ℝ)
    (hC : 0 < C) (hB : 0 < B) (hq : 0 ≤ q) (hqSmall : q < 1) (hD : 0 ≤ D)
    (he : ∀ n, 0 ≤ e n) (hInitial : C * B * e 0 ≤ q)
    (hStep : ∀ n, e (n + 1) ≤ C * B ^ n * (e n) ^ 2)
    (hCorrection : ∀ n, |d n| ≤ D * B ^ n * e n) : Summable (fun n => |d n|) := by
  have hGeo : Summable (fun n : ℕ => (D / (C * B)) * q ^ n) :=
    (summable_geometric_of_lt_one hq hqSmall).mul_left _
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) hGeo
  have hScale : 0 < C * B := mul_pos hC hB
  have hN : n ≤ 2 ^ n := n.lt_two_pow_self.le
  calc
    |d n| ≤ D * B ^ n * e n := hCorrection n
    _ = (D / (C * B)) * (C * B ^ (n + 1) * e n) := by
      rw [pow_succ]
      field_simp [hScale.ne', hC.ne', hB.ne'] <;> ring
    _ ≤ (D / (C * B)) * q ^ (2 ^ n : ℕ) :=
      mul_le_mul_of_nonneg_left
        (kam_quadratic_majorant e C B q hC.le hB.le hq he hInitial hStep n)
        (div_nonneg hD hScale.le)
    _ ≤ (D / (C * B)) * q ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hqSmall.le hN)
        (div_nonneg hD hScale.le)

end Coelestis.ClassicalMechanics
