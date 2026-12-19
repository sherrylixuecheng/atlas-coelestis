import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Filter

/-!
# NE-21 · Pawula's truncation theorem for scalar transition moments

At a fixed starting state, the increment laws are nonnegative probability
measures on the real line, with integrable powers. Assume the time-normalized
moments have finite right limits. Cauchy–Schwarz yields an inequality on these
limits, which propagates each nonzero order above two to arbitrarily high
orders. The missing factorial normalization does not change which coefficients
vanish. The statement concerns the coefficients of a formal expansion.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.Nonequilibrium

/-- Time-normalized moment of a scalar increment law. -/
noncomputable def pawulaMoment (μ : ℝ → Measure ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (∫ x, x ^ n ∂μ t) / t

private theorem integral_pow_sq_le (ν : Measure ℝ)
    (hIntegrable : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) ν) (a b : ℕ) :
    (∫ x, x ^ (a + b) ∂ν) ^ 2 ≤ (∫ x, x ^ (2 * a) ∂ν) * (∫ x, x ^ (2 * b) ∂ν) := by
  have hLp (n : ℕ) : MemLp (fun x : ℝ => x ^ n) 2 ν := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    simpa only [← pow_mul, Nat.mul_comm n 2] using hIntegrable (2 * n)
  have hInner (m n : ℕ) :
      inner ℝ ((hLp m).toLp _) ((hLp n).toLp _) = ∫ x, x ^ (m + n) ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hLp m).coeFn_toLp, (hLp n).coeFn_toLp] with x hm hn
    rw [hm, hn, RCLike.inner_apply', pow_add]
    rfl
  simpa only [hInner, pow_two, two_mul] using
    real_inner_mul_inner_self_le ((hLp a).toLp _) ((hLp b).toLp _)

/-- One Cauchy–Schwarz inequality survives the small-time limit. -/
theorem pawula_moment_limit_sq_le (μ : ℝ → Measure ℝ) (c : ℕ → ℝ)
    (hIntegrable : ∀ t > 0, ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) (μ t))
    (hLimit : ∀ n ≥ 1, Tendsto (pawulaMoment μ n) (𝓝[>] 0) (𝓝 (c n)))
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    c (a + b) ^ 2 ≤ c (2 * a) * c (2 * b) := by
  apply le_of_tendsto_of_tendsto ((hLimit (a + b) (by omega)).pow 2)
    ((hLimit (2 * a) (by omega)).mul (hLimit (2 * b) (by omega)))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hPos : 0 < t := ht
  simp only [pawulaMoment, div_pow, div_mul_div_comm, ← pow_two]
  exact (div_le_div_iff_of_pos_right (pow_pos hPos 2)).2
    (integral_pow_sq_le (μ t) (hIntegrable t hPos) a b)

/-- Any nonzero order above two forces nonzero orders at arbitrarily
large indices. In particular an eventually zero expansion stops by order two. -/
theorem pawula_truncation (μ : ℝ → Measure ℝ) [∀ t, IsProbabilityMeasure (μ t)] (c : ℕ → ℝ)
    (hIntegrable : ∀ t > 0, ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) (μ t))
    (hLimit : ∀ n ≥ 1, Tendsto (pawulaMoment μ n) (𝓝[>] 0) (𝓝 (c n))) :
    (∀ n ≥ 3, c n = 0) ∨ (∀ N : ℕ, ∃ n ≥ N, c n ≠ 0) := by
  by_cases hTruncated : ∀ n ≥ 3, c n = 0
  · exact Or.inl hTruncated
  · right
    push Not at hTruncated
    obtain ⟨n₀, hn₀, hNonzero⟩ := hTruncated
    have hStep (n : ℕ) (hn : 3 ≤ n) (hcn : c n ≠ 0) : c (2 * (n - 1)) ≠ 0 := by
      have h := pawula_moment_limit_sq_le μ c hIntegrable hLimit
        (a := 1) (b := n - 1) (by omega) (by omega)
      rw [show 1 + (n - 1) = n by omega] at h
      intro hZero
      rw [hZero, mul_zero] at h
      exact (not_le_of_gt (sq_pos_of_ne_zero hcn)) h
    have unbounded (N : ℕ) : ∃ n ≥ N, 3 ≤ n ∧ c n ≠ 0 := by
      induction N with
      | zero => exact ⟨n₀, Nat.zero_le _, hn₀, hNonzero⟩
      | succ N ih =>
          obtain ⟨n, hn, hnThree, hnNonzero⟩ := ih
          exact ⟨2 * (n - 1), by omega, by omega, hStep n hnThree hnNonzero⟩
    intro N
    obtain ⟨n, hn, _, hcn⟩ := unbounded N
    exact ⟨n, hn, hcn⟩

end Coelestis.Nonequilibrium
