import Mathlib

/-!
# PP-10 · Regulated limit for a constant diagonal chiral heat symbol

For a finite diagonal heat insertion with real eigenvalues and signed
chirality weights, cancellation of the zeroth and first spectral
moments leaves the quadratic trace coefficient after dividing by t².
The scalar Taylor remainder is controlled at each eigenvalue and
then summed. This result concerns the constant diagonal symbol.
Variable electromagnetic backgrounds need an interacting heat-kernel
expansion.
-/

set_option autoImplicit false
open Filter Asymptotics Set
open scoped Topology BigOperators

namespace Coelestis.ParticlePhysics

theorem chiral_scalar_heat_remainder_limit (a : ℝ) :
    Tendsto (fun t : ℝ => (Real.exp (t * a) - 1 - t * a) / t ^ 2)
      (𝓝[>] 0) (𝓝 (a ^ 2 / 2)) := by
  let r (y : ℝ) := Real.exp y - ∑ n ∈ Finset.range 3, y ^ n / (n.factorial : ℝ)
  have hr : Tendsto (fun y : ℝ => r y / y ^ 2) (𝓝 0) (𝓝 0) :=
    (Real.exp_sub_sum_range_succ_isLittleO_pow 2).tendsto_div_nhds_zero
  have ha : Tendsto (fun t : ℝ => t * a) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => t * a) := by fun_prop
    simpa using (h.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  by_cases h₀ : a = 0
  · simp [h₀]
  have hlim := (((hr.comp ha).const_mul (a ^ 2)).add_const (a ^ 2 / 2))
  have heq : (fun t : ℝ => a ^ 2 * (r (t * a) / (t * a) ^ 2) + a ^ 2 / 2) =ᶠ[𝓝[>] 0]
      fun t => (Real.exp (t * a) - 1 - t * a) / t ^ 2 := by
    filter_upwards [ht] with t htp
    dsimp only [r]
    norm_num [Finset.sum_range_succ]
    field_simp [htp.ne', h₀] <;> ring
  simpa only [Function.comp_def, mul_zero, zero_add] using hlim.congr' heq

theorem chiral_diagonal_heat_limit {ι : Type*} [Fintype ι]
    (s eigenvalue : ι → ℝ) (h₀ : ∑ i, s i = 0) (h₁ : ∑ i, s i * eigenvalue i = 0) :
    Tendsto (fun t : ℝ => (∑ i, s i * Real.exp (t * eigenvalue i)) / t ^ 2)
      (𝓝[>] 0) (𝓝 (∑ i, s i * (eigenvalue i ^ 2 / 2))) := by
  have h := tendsto_finsetSum Finset.univ (fun i _ =>
    (chiral_scalar_heat_remainder_limit (eigenvalue i)).const_mul (s i))
  apply h.congr'
  filter_upwards [] with t
  have hc : (∑ i, s i * (Real.exp (t * eigenvalue i) - 1 - t * eigenvalue i)) =
      ∑ i, s i * Real.exp (t * eigenvalue i) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    have hd : (∑ i, s i * (t * eigenvalue i)) = t * ∑ i, s i * eigenvalue i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [h₀, hd, h₁, mul_zero, sub_zero, sub_zero]
  simp_rw [← mul_div_assoc, ← Finset.sum_div, hc]

theorem chiral_diagonal_heat_limit_zero_weights {ι : Type*} [Fintype ι]
    (eigenvalue : ι → ℝ) :
    Tendsto (fun t : ℝ => (∑ i, (0 : ℝ) * Real.exp (t * eigenvalue i)) / t ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0))

end Coelestis.ParticlePhysics
