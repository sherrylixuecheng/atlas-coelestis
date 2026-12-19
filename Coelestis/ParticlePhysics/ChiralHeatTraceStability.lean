import Mathlib

/-!
# PP-10 · Finite regulated chiral trace stability

For a finite basis and diagonal chirality weights, an entrywise small
error in the regulated heat kernel produces a trace error bounded by
the sum of the absolute weights times the uniform diagonal error.
An error tending to zero therefore leaves the regulated coefficient
unchanged. The interacting heat-kernel estimate, unbounded operator
construction, and continuum anomaly coefficient are separate.
-/

set_option autoImplicit false

open Filter
open scoped Topology BigOperators

namespace Coelestis.ParticlePhysics

/-- An entrywise remainder bound gives a finite chiral trace bound. -/
theorem chiral_heat_trace_error_bound {ι : Type*} [Fintype ι]
    (χ a b : ι → ℝ) (ε : ℝ) (h : ∀ i, |a i - b i| ≤ ε) :
    |(∑ i, χ i * a i) - (∑ i, χ i * b i)| ≤ (∑ i, |χ i|) * ε := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem chiral_heat_trace_error_tendsto {ι X : Type*} [Fintype ι]
    (χ : ι → ℝ) (a b : X → ι → ℝ) (l : Filter X)
    (ε : X → ℝ) (hε : Tendsto ε l (𝓝 0))
    (h : ∀ᶠ x in l, ∀ i, |a x i - b x i| ≤ ε x) :
    Tendsto (fun x => (∑ i, χ i * a x i) - (∑ i, χ i * b x i)) l (𝓝 0) := by
  have hUpper : Tendsto (fun x => (∑ i, |χ i|) * ε x) l (𝓝 0) := by
    simpa using hε.const_mul (∑ i, |χ i|)
  apply squeeze_zero_norm' ?_ hUpper
  exact h.mono fun x hx => by
    simpa only [Real.norm_eq_abs] using chiral_heat_trace_error_bound χ (a x) (b x) (ε x) hx

end Coelestis.ParticlePhysics
