import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic

/-!
# Bounded partial traces without coercivity, and their exact growth with it (GR-38)

GR-38.1 and GR-38.3 use the lower bound `c ‖v‖² ≤ ‖C v‖²`, `c > 0`. It cannot be dropped: on any
complex inner product space the nonzero functional `v ↦ ⟪b, v⟫`, `‖b‖ = 1`, has all partial
traces at most one. With `c ‖v‖² ≤ ‖C v‖² ≤ d ‖v‖²` every partial trace over `n` orthonormal
vectors lies between `c n` and `d n`, so its size carries the rank and nothing else.

Setting: abstract complex inner product spaces; no spacetime structure.
Proof sketch: Bessel's inequality; sum the two pointwise bounds.
Catalogue id: GR-38. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Coelestis.GeneralRelativity

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A nonzero bounded map whose partial traces are uniformly bounded on any space. -/
theorem rank_one_partial_traces_bounded {b : H} (hUnit : ‖b‖ = 1) :
    innerSL ℂ b ≠ 0 ∧
      ∀ (n : ℕ) (e : Fin n → H), Orthonormal ℂ e → ∑ i, ‖innerSL ℂ b (e i)‖ ^ 2 ≤ 1 := by
  constructor
  · intro hZero
    have h := congrArg (fun f => ‖f b‖) hZero
    simp [innerSL_apply_apply, inner_self_eq_norm_sq_to_K, hUnit] at h
  · intro n e he
    have h := he.sum_inner_products_le (x := b) (s := Finset.univ)
    rw [hUnit, one_pow] at h
    calc ∑ i, ‖innerSL ℂ b (e i)‖ ^ 2 = ∑ i, ‖⟪e i, b⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [innerSL_apply_apply, norm_inner_symm]
      _ ≤ 1 := h

/-- Two-sided coercivity makes partial traces proportional to the number of vectors. -/
theorem partial_trace_two_sided (C : H →L[ℂ] K) {c d : ℝ}
    (hLower : ∀ v : H, c * ‖v‖ ^ 2 ≤ ‖C v‖ ^ 2) (hUpper : ∀ v : H, ‖C v‖ ^ 2 ≤ d * ‖v‖ ^ 2)
    {n : ℕ} {e : Fin n → H} (he : Orthonormal ℂ e) :
    c * n ≤ ∑ i, ‖C (e i)‖ ^ 2 ∧ ∑ i, ‖C (e i)‖ ^ 2 ≤ d * n := by
  have hSum (x : ℝ) : ∑ i : Fin n, x * ‖e i‖ ^ 2 = x * n := by
    simp [he.1, mul_comm]
  constructor
  · rw [← hSum c]
    exact Finset.sum_le_sum fun i _ => hLower (e i)
  · rw [← hSum d]
    exact Finset.sum_le_sum fun i _ => hUpper (e i)

end Coelestis.GeneralRelativity
