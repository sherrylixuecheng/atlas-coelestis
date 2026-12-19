import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Monomer saturation in the mass-action model (PS-19)

Write the total surfactant concentration in units of the critical scale
as t=x+n xⁿ, with x the dimensionless monomer concentration. For fixed
t≥1 and sufficiently large aggregation number, x is below 1 and arbitrarily
close to it. The two-sided bound follows from exponential decay of the small-monomer branch.
-/

set_option autoImplicit false

open Filter Topology

namespace Coelestis.SoftMatter

/-- Every nonnegative mass-action family at or above the critical scale saturates at one. -/
theorem micelle_monomer_saturation (t : ℝ) (x : ℕ → ℝ) (hAbove : 1 ≤ t)
    (hX : ∀ n, 0 ≤ x n) (hBalance : ∀ n, t = x n + (n : ℝ) * x n ^ n) :
    Filter.Tendsto x Filter.atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let y := max 0 (1 - ε / 2)
  have hy : 0 ≤ y := le_max_left _ _
  have hYlt : y < 1 := max_lt zero_lt_one (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have hDecay := tendsto_self_mul_const_pow_of_lt_one hy hYlt
  have hSmall : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) * y ^ n < t - y :=
    hDecay.eventually (eventually_lt_nhds (show (0 : ℝ) < t - y by linarith))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hSmall
  refine ⟨max N M, fun n hn => ?_⟩
  have hUpper : x n < 1 := by
    by_contra! hx
    have hPow : 1 ≤ x n ^ n := one_le_pow₀ hx
    have hProd := mul_le_mul_of_nonneg_left hPow (Nat.cast_nonneg (α := ℝ) n)
    have hBeyond : t < (n : ℝ) :=
      hN.trans_le (Nat.cast_le.mpr ((le_max_left N M).trans hn))
    linarith [hBalance n]
  have hLower : y < x n := by
    by_contra! hx
    have hProd := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hX n) hx n)
      (Nat.cast_nonneg (α := ℝ) n)
    have hBound := hM n ((le_max_right N M).trans hn)
    linarith [hBalance n]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right (0 : ℝ) (1 - ε / 2)], by linarith⟩

/-- The physical root exists and is unique for every nonnegative loading. -/
theorem micelle_unique (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    ∃! x : ℝ, 0 ≤ x ∧ t = x + (n : ℝ) * x ^ n := by
  let f := fun x : ℝ => x + (n : ℝ) * x ^ n
  have hz : f 0 = 0 := by cases n <;> simp [f]
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    intro x hx y _ hxy
    exact add_lt_add_of_lt_of_le hxy
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le n) (Nat.cast_nonneg n))
  have he : t ∈ Set.Icc (f 0) (f t) := by
    rw [hz]
    exact ⟨ht, le_add_of_nonneg_right (by positivity)⟩
  obtain ⟨x, hx, heq⟩ := intermediate_value_Icc ht (show ContinuousOn f _ by unfold f; fun_prop) he
  exact ⟨x, ⟨hx.1, heq.symm⟩, fun y hy => hmono.injOn hy.1 hx.1 (hy.2.symm.trans heq.symm)⟩

/-- Below threshold the free monomer tends to the entire scaled loading. -/
theorem micelle_dilute_limit (t : ℝ) (x : ℕ → ℝ) (ht : 0 ≤ t) (hlt : t < 1)
    (hx : ∀ n, 0 ≤ x n) (hbal : ∀ n, t = x n + (n : ℝ) * x n ^ n) :
    Tendsto x atTop (𝓝 t) := by
  have hub (n : ℕ) : x n ≤ t := by
    rw [hbal n]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (hx n) n))
  have hlim := (tendsto_const_nhds (x := t)).sub (tendsto_self_mul_const_pow_of_lt_one ht hlt)
  rw [sub_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds ?_ hub
  intro n
  change t - n * t ^ n ≤ x n
  linarith [hbal n, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx n) (hub n) n)
    (Nat.cast_nonneg (α := ℝ) n)]

end Coelestis.SoftMatter
