import CoelestisStatements.GeneralRelativity.HawkingPenroseJacobiFocusing
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# GR-45 · Conjugate points obstruct maximization (scalar index form)

Along a timelike geodesic with one transverse direction (a timelike geodesic of a
two-dimensional spacetime), a variation with transverse displacement `η(t)` (unit-speed
parameter `t`, `η` vanishing at the endpoints) changes the proper time on `[a, c]` to second
order by `-I(η)`, where the index form is

`I(η) = ∫_a^c (η'(t)² - k(t) η(t)²) dt`, with `k = R_ab K^a K^b` the tidal curvature.

A segment that maximizes proper time therefore has `I(η) ≥ 0` for every admissible variation
(`IndexFormNonneg`). The admissible class is that of piecewise `C¹` fields: `η` continuous on
`[a, c]`, vanishing at both ends, differentiable with locally continuous derivative off a
finite set of break points, and with bounded derivative.

Obstruction step of the Hawking–Penrose argument (Hawking and Penrose 1970): if a nonzero
solution of `y'' + k y = 0` vanishes at `a` and `b` (a conjugate pair), then on every longer
interval `[a, c]`, `c > b`, some admissible variation has negative index form, so no segment
reaching past the conjugate point maximizes proper time. Proof (broken-field argument): extend
`y` by zero past `b` and subtract `ε y'(b) φ` with `φ(t) = (t - a)(c - t)`. Integration by parts
against the Jacobi equation gives `I(ỹ) = 0` and `I(ỹ, φ) = y'(b) φ(b)`, so
`I = ε y'(b)² (ε I(φ) - 2 φ(b)) < 0` for small `ε > 0`. The slope `y'(b)` is nonzero because
`y(b) = y'(b) = 0` would force `y ≡ 0` (energy estimate for `y² + y'²`).

This discharges the assumed obstruction `hObstruction` of
`hawking_penrose_incomplete_of_compact_time_level` (GR-45.2) in the scalar model, in addition
to the focusing input derived in `HawkingPenroseJacobiFocusing`: the remaining geometric inputs
are causal-line extraction `hLine` and the second-variation necessary condition for maximizing
complete geodesics. Not covered: the derivation of the second-variation formula from the
Lorentzian metric, the matrix index form for more than one transverse direction, null
geodesics.
-/

namespace Coelestis.GeneralRelativity

open Set Filter Topology MeasureTheory

/-- The scalar index form `∫_a^c (η'² - k η²)` of a transverse variation `η` with derivative `η'`. -/
noncomputable def jacobiIndexForm (k : ℝ → ℝ) (a c : ℝ) (η η' : ℝ → ℝ) : ℝ :=
  ∫ t in a..c, (η' t ^ 2 - k t * η t ^ 2)

/-- Piecewise `C¹` transverse variations on `[a, c]` with fixed endpoints: continuous, vanishing
at `a` and `c`, differentiable with derivative `η'` continuous at every interior point outside a
finite break set, and `η'` bounded on `[a, c]`. -/
def JacobiAdmissibleVariation (a c : ℝ) (η η' : ℝ → ℝ) : Prop :=
  ContinuousOn η (Icc a c) ∧ η a = 0 ∧ η c = 0 ∧
    (∃ B : Finset ℝ, ∀ t ∈ Ioo a c, t ∉ B → HasDerivAt η (η' t) t ∧ ContinuousAt η' t) ∧
    ∃ M : ℝ, ∀ t ∈ Icc a c, |η' t| ≤ M

/-- Second-order necessary condition for a segment `[a, c]` maximizing proper time: the index
form is nonnegative on every admissible variation. -/
def JacobiIndexFormNonneg (k : ℝ → ℝ) (a c : ℝ) : Prop :=
  ∀ η η' : ℝ → ℝ, JacobiAdmissibleVariation a c η η' → 0 ≤ jacobiIndexForm k a c η η'

/-- Obstruction beyond a conjugate point (scalar index form): if a nonzero solution of
`y'' + k y = 0` vanishes at `a < b`, then for every `c > b` some piecewise `C¹` variation on
`[a, c]` with fixed endpoints has negative index form. -/
theorem jacobi_indexForm_neg_beyond_conjugate {k : ℝ → ℝ} (hk : Continuous k) {a b c : ℝ}
    (hab : a < b) (hbc : b < c) {y v : ℝ → ℝ}
    (hSol : ∀ t ∈ Icc a b, HasDerivWithinAt y (v t) (Icc a b) t ∧
      HasDerivWithinAt v (-(k t * y t)) (Icc a b) t)
    (hya : y a = 0) (hyb : y b = 0) (hNonzero : ∃ t ∈ Icc a b, y t ≠ 0) :
    ∃ η η' : ℝ → ℝ, JacobiAdmissibleVariation a c η η' ∧ jacobiIndexForm k a c η η' < 0 := by
  sorry

/-- GR-45.2 with both the focusing input and the conjugate-point obstruction derived in the
scalar Jacobi model: complete geodesics with continuous tidal curvature satisfying the
convergence and generic conditions carry conjugate points, and a complete maximizing geodesic
has nonnegative index form on every segment (second-variation necessary condition). The
causal-line extraction remains an explicit input. -/
theorem hawking_penrose_incomplete_of_compact_time_level_index {M G : Type*}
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
    (hSecondVariation : ∀ g, complete g → maximizing g →
      ∀ a c, a < c → JacobiIndexFormNonneg (tidal g) a c) :
    ∃ g, maximizing g ∧ ¬ complete g := by
  sorry

end Coelestis.GeneralRelativity
