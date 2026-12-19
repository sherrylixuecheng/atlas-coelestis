import Mathlib

/-!
# PP-10 · Chiral heat expansion for a bounded operator

A bounded heat insertion in a real Banach algebra has a third-order
operator-norm remainder after the quadratic exponential expansion.
Applying any bounded linear chiral trace preserves that order. The
zeroth and first moment cancellations then give the regulated limit
without diagonalizing the insertion or requiring a commutative algebra.
This addresses bounded symbols. The interacting differential operator
and its local heat kernel are outside this Banach-algebra model.
-/

set_option autoImplicit false

open Filter Asymptotics NormedSpace Set
open scoped Topology

namespace Coelestis.ParticlePhysics

/-- The Banach-algebra exponential has a cubic norm remainder. -/
theorem chiral_bounded_exp_cubic_remainder
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] :
    (fun X : A => exp X - (1 + X + (1 / 2 : ℝ) • X ^ 2)) =O[𝓝 0]
      (fun X => ‖X‖ ^ 3) := by
  have h := (exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := A)).isBigO_sub_partialSum_pow 3
  simpa [FormalMultilinearSeries.partialSum, expSeries_apply_eq, Finset.sum_range_succ,
    Nat.factorial, one_div, add_assoc] using h

/-- Projecting the bounded heat operator onto chirality leaves only the quadratic term at order two. -/
theorem chiral_bounded_heat_trace_limit
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (L : A →L[ℝ] ℝ) (B : A) (hZero : L 1 = 0) (hLinear : L B = 0) :
    Tendsto (fun t : ℝ => L (exp (t • B)) / t ^ 2) (𝓝[>] 0) (𝓝 (L (B ^ 2) / 2)) := by
  let q : ℝ := L (B ^ 2) / 2
  let R (t : ℝ) : A := exp (t • B) - (1 + t • B + (1 / 2 : ℝ) • (t • B) ^ 2)
  have hMap (t : ℝ) : L (R t) = L (exp (t • B)) - t ^ 2 * q := by
    simp only [R, q, map_sub, map_add, smul_pow, map_smul, smul_smul, hZero, hLinear,
      smul_eq_mul, mul_zero, add_zero, zero_add]
    ring
  have hT : Tendsto (fun t : ℝ => t • B) (𝓝 0) (𝓝 0) := by
    have hCont : Continuous (fun t : ℝ => t • B) := by fun_prop
    simpa using hCont.tendsto (0 : ℝ)
  have hA := (chiral_bounded_exp_cubic_remainder (A := A)).comp_tendsto hT
  obtain ⟨C, hC⟩ := isBigO_iff.mp hA
  have hBound : (fun t : ℝ => L (exp (t • B)) - t ^ 2 * q) =O[𝓝 0]
      (fun t => t ^ 3) := by
    refine isBigO_iff.mpr ⟨‖L‖ * C * ‖B‖ ^ 3, ?_⟩
    filter_upwards [hC] with t ht
    rw [← hMap]
    calc
      ‖L (R t)‖ ≤ ‖L‖ * ‖R t‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (C * ‖‖t • B‖ ^ 3‖) :=
        mul_le_mul_of_nonneg_left ht (norm_nonneg _)
      _ = (‖L‖ * C * ‖B‖ ^ 3) * ‖t ^ 3‖ := by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg (t • B)) _), norm_smul, norm_pow, mul_pow]
        ring
  have hSmall := hBound.trans_isLittleO (isLittleO_pow_pow (𝕜 := ℝ) (by decide : 2 < 3))
  have hLim := (hSmall.tendsto_div_nhds_zero.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).add_const q
  have hEq : (fun t : ℝ => (L (exp (t • B)) - t ^ 2 * q) / t ^ 2 + q) =ᶠ[𝓝[>] 0]
      fun t => L (exp (t • B)) / t ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    field_simp [ht'.ne'] <;> ring
  simpa [q] using hLim.congr' hEq

end Coelestis.ParticlePhysics
