import CoelestisStatements.MaterialsResponse.StonerWohlfarthAstroidCriticalPoints

import Mathlib.Analysis.Calculus.Deriv.Slope

import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# MR-16 · The astroid is the threshold of the metastable minimum

Theory: reduced Stoner–Wohlfarth energy `sin² θ/2 - h_x cos θ - h_y sin θ` with an oblique field
`h_x = a³ > 0`, `h_y = b³ > 0`. The metastable state lies in the quadrant `cos θ < 0 < sin θ`,
opposite to the easy-axis component of the field.

Results. (1) A critical point in that quadrant exists only if `a² + b² ≤ 1`. (2) A local minimum in
that quadrant exists if and only if `a² + b² < 1`. Along a ray `(h_x, h_y) = h (cos ψ, sin ψ)` the
quantity `a² + b² = h^{2/3} (cos^{2/3} ψ + sin^{2/3} ψ)` increases with `h`, so the astroid field is
the least field without a metastable minimum.

Proof idea. For (1), with `c = -cos θ`, `s = sin θ`, `r² = a² + b²`, the identity
`2a³ - 3a²(rc) + (rc)³ = (a - rc)²(2a + rc)` and its partner give `s c ≥ r³ s c`. For (2), the
torque is negative at the angle `(cos, sin) = (-a/r, b/r)` and positive at `π`, so the minimum of
the energy on the arc between them is interior; on the astroid the merged point is not a minimum.
Catalogue id: MR-16. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Filter Topology Set

namespace Coelestis.MaterialsResponse

/-- A critical point in the metastable quadrant forces the field inside or on the astroid. -/
theorem sw_metastable_critical_inside_astroid {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hCos : Real.cos θ < 0) (hSin : 0 < Real.sin θ)
    (hTorque : swTorque (a ^ 3) (b ^ 3) θ = 0) : a ^ 2 + b ^ 2 ≤ 1 := by
  sorry

/-- Strictly inside the astroid a metastable local minimum exists. -/
theorem sw_metastable_minimum_exists {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hInside : a ^ 2 + b ^ 2 < 1) :
    ∃ θ : ℝ, Real.cos θ < 0 ∧ 0 < Real.sin θ ∧ IsLocalMin (swEnergy (a ^ 3) (b ^ 3)) θ := by
  sorry

/-- **Switching threshold.** At an oblique field a metastable local minimum exists exactly strictly
inside the astroid. -/
theorem sw_metastable_minimum_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∃ θ : ℝ, Real.cos θ < 0 ∧ 0 < Real.sin θ ∧ IsLocalMin (swEnergy (a ^ 3) (b ^ 3)) θ) ↔
      a ^ 2 + b ^ 2 < 1 := by
  sorry

end Coelestis.MaterialsResponse
