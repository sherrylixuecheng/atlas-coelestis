import CoelestisStatements.AdvancedQuantum.KochenSpecker

/-!
# QA-12 · Kochen–Specker in dimension three and above; the assignment in dimension two

Setting: finite-dimensional real or complex inner-product spaces and the value assignments
`IsKSAssignment` of `KochenSpecker.lean`.

* `kochen_specker_of_three_le`: no assignment exists once the dimension is at least three. This
  covers the case `d = 3` left open by `kochen_specker`, which assumes `4 ≤ d`.
* `not_isKSAssignment_of_finrank_eq_zero`, `isKSAssignment_one_of_finrank_eq_one`,
  `isKSAssignment_ksTwo`: the statement is false in dimensions one and two, and true for the
  trivial reason in dimension zero. So "three" cannot be lowered.

Proof idea for `d ≥ 3` (Bell's argument with integer angles). Take an orthonormal basis whose first
vector has value one, and restrict to the real span of three basis vectors. If two orthogonal
vectors of the resulting three-space have value zero, their whole plane has value zero. From this
one gets: if `(a, b, 0)` has value one, then so does `(p a - q b, p b + q a, 0)`, whenever
`q (1 + γ²) = γ p` has a real solution `γ`. Use `(p, q) = (5, 2), (5, 2), (7, 3), (7, 3)`. The product
`(5 + 2i)² (7 + 3i)² = 1682 i` is imaginary, so value one is carried from `(1, 0, 0)` to
`(0, 1682, 0)`, which is orthogonal to it. That is a contradiction.

Catalogue id QA-12. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

open Module

/-- The explicit value assignment on `ℂ²`: the unit vector `(a, b)` gets value one when
`|a| > |b|`; ties are broken by the sign of the real part, then of the imaginary part, of `ā b`. -/
noncomputable def ksTwo (x : EuclideanSpace ℂ (Fin 2)) : ℕ := by
  classical
  exact if ‖x 1‖ < ‖x 0‖ ∨ (‖x 0‖ = ‖x 1‖ ∧
    (0 < (starRingEnd ℂ (x 0) * x 1).re ∨
      ((starRingEnd ℂ (x 0) * x 1).re = 0 ∧ 0 < (starRingEnd ℂ (x 0) * x 1).im))) then 1 else 0

/-! ### The real three-dimensional core -/

/-! ### Transfer to an inner-product space -/

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **QA-12 · Kochen–Specker theorem, `dim ≥ 3`.** On a real or complex inner-product space of
finite dimension at least three there is no Kochen–Specker value assignment. -/
theorem kochen_specker_of_three_le [FiniteDimensional 𝕜 E] (hdim : 3 ≤ finrank 𝕜 E)
    (v : E → ℕ) : ¬ IsKSAssignment 𝕜 v := by
  sorry

/-! ### Dimensions zero, one and two -/

/-- In dimension zero the empty basis has value sum zero, so there is no assignment. -/
theorem not_isKSAssignment_of_finrank_eq_zero (hdim : finrank 𝕜 E = 0) (v : E → ℕ) :
    ¬ IsKSAssignment 𝕜 v := by
  sorry

/-- In dimension one the constant value one is an assignment. -/
theorem isKSAssignment_one_of_finrank_eq_one (hdim : finrank 𝕜 E = 1) :
    IsKSAssignment 𝕜 (fun _ : E => 1) := by
  sorry

/-- In dimension two an explicit assignment exists, so the bound three in
`kochen_specker_of_three_le` is sharp. -/
theorem isKSAssignment_ksTwo : IsKSAssignment ℂ ksTwo := by
  sorry

end Coelestis.AdvancedQuantum
