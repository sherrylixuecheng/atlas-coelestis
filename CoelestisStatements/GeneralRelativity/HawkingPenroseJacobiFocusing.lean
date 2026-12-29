import CoelestisStatements.GeneralRelativity.HawkingPenroseCompactLevel
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# GR-45 · Conjugate points on complete geodesics from convergence and genericity (scalar Jacobi equation)

Along a causal geodesic with one transverse direction (a timelike geodesic of a
two-dimensional spacetime), Jacobi fields satisfy the scalar Jacobi equation
`y'' + k(t) y = 0`, where `k(t) = R_ab K^a K^b` is the tidal curvature along the tangent `K`.
The timelike convergence condition is `k ≥ 0`; the generic condition for one transverse
direction is `k(t₀) ≠ 0` at some parameter, hence `k(t₀) > 0`.

Focusing step of the Hawking–Penrose theorem (Hawking and Penrose 1970): if the geodesic is complete, the
Jacobi field with `y(t₀) = 1`, `y'(t₀) = 0` vanishes both before and after `t₀`, so the
geodesic carries a pair of conjugate points. Proof: while `y > 0` the field is concave,
`y'` is nonincreasing and `y ≤ 1`; on a short window after `t₀` where `k ≥ k(t₀)/2` the
field stays above `1/2`, so `y'` drops below `-k(t₀) δ / 4`, and `y` reaches zero within an
explicit time. Reflecting the parameter gives the earlier zero. Global solutions on compact
intervals come from `CRNT.exists_linear_ode_Icc`; the two halves are glued at `t₀`.

This discharges the assumed focusing input `hFocus` of
`hawking_penrose_incomplete_of_compact_time_level` (GR-45.2) in the scalar Jacobi model:
`hawking_penrose_incomplete_of_compact_time_level_jacobi` keeps the causal-line extraction
`hLine` and the conjugate-point obstruction `hObstruction` as hypotheses. Not covered:
the matrix Jacobi equation for more than one transverse direction (where the generic
condition enters through the shear term), and null geodesics.
-/

namespace Coelestis.GeneralRelativity

open Set Filter Topology

/-- A pair of conjugate points of the scalar Jacobi equation `y'' + k y = 0`: a solution on
`[a, b]`, `a < b`, vanishing at both ends and nonzero somewhere. -/
def JacobiConjugatePair (k : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, a < b ∧ ∃ y v : ℝ → ℝ,
    (∀ t ∈ Icc a b, HasDerivWithinAt y (v t) (Icc a b) t ∧
      HasDerivWithinAt v (-(k t * y t)) (Icc a b) t) ∧
    y a = 0 ∧ y b = 0 ∧ ∃ t ∈ Icc a b, y t ≠ 0

/-- Focusing on a complete geodesic with one transverse direction: under the convergence
condition `k ≥ 0` and the generic condition `k(t₀) > 0`, the scalar Jacobi equation has a pair
of conjugate points. -/
theorem jacobi_conjugatePair_of_generic {k : ℝ → ℝ} (hk : Continuous k)
    (hNonneg : ∀ t, 0 ≤ k t) (hGeneric : ∃ t, 0 < k t) : JacobiConjugatePair k := by
  sorry

/-- GR-45.2 with the focusing input derived: in the scalar Jacobi model, the convergence and
generic conditions along complete geodesics replace the assumed `hFocus`. The causal-line
extraction and the conjugate-point obstruction to maximization remain explicit inputs. -/
theorem hawking_penrose_incomplete_of_compact_time_level_jacobi {M G : Type*}
    [TopologicalSpace M] {chronological : M → M → Prop} {time : M → ℝ}
    (hTime : Continuous time) (axis : ℝ → M) (hAxis : Continuous axis)
    (hCoordinate : ∀ t, time (axis t) = t)
    (hOrdered : ∀ s t, s < t → chronological (axis s) (axis t))
    (hCompact : IsCompact (time ⁻¹' {0}))
    (complete maximizing : G → Prop) (tidal : G → ℝ → ℝ)
    (hLine : CompactTimeBottleneck chronological (time ⁻¹' {0}) → ∃ g, maximizing g)
    (hContinuous : ∀ g, complete g → Continuous (tidal g))
    (hConvergence : ∀ g, complete g → ∀ t, 0 ≤ tidal g t)
    (hGeneric : ∀ g, complete g → ∃ t, 0 < tidal g t)
    (hObstruction : ∀ g, JacobiConjugatePair (tidal g) → ¬ maximizing g) :
    ∃ g, maximizing g ∧ ¬ complete g := by
  sorry

end Coelestis.GeneralRelativity
