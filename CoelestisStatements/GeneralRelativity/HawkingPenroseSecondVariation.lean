import CoelestisStatements.GeneralRelativity.HawkingPenroseIndexObstruction
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# GR-45 · Second variation of proper time and the index form (scalar model)

Setting. A timelike geodesic of a two-dimensional spacetime (one transverse direction),
parametrized by proper time `t`, in Fermi coordinates `(t, x)` along it (signature `(-, +)`).
Model assumption: the metric is taken as its expansion to second order in the transverse
coordinate,

`ds² = -(1 + k(t) x²) dt² + dx²`,

where `k(t) = R_ab K^a K^b` is the tidal curvature along the tangent `K`; the Jacobi equation of
this metric along `x = 0` is `y'' + k y = 0`. The higher Fermi terms (`O(x³)` in `g_tt`, `O(x²)` in
`g_tx` and `g_xx - 1`) change the proper time of the curves below only at order `ε³`, so they do
not affect the second variation; this justification is stated here and not formalized.

Variations. For a piecewise `C¹` fixed-endpoint field `η` on `[a, c]`
(`JacobiAdmissibleVariation`, the class accepted for `hSecondVariation`) the varied curve is
`t ↦ (t, ε η(t))`, with proper time

`τ(ε) = ∫_a^c √(1 + k(t) (ε η(t))² - (ε η'(t))²) dt`   (`jacobiProperTime`).

Results.
* `jacobiProperTime_deriv_deriv`: `τ'(0) = 0` and `τ''(0) = -I(η)`, where
  `I(η) = ∫_a^c (η'² - k η²)` is the index form `jacobiIndexForm`; `τ` is differentiable on a
  neighbourhood of `0` (`jacobiProperTime_secondVariation`, by differentiation under the integral
  with a dominating constant). Also `τ(0) = c - a` and `|τ(ε) - (c - a) + ε² I / 2| ≤ C ε⁴`.
* `jacobiIndexFormNonneg_of_properTimeLocalMax`: if the geodesic segment locally maximizes proper
  time among these variations (`JacobiProperTimeLocalMax`: for each admissible `η`, `τ(ε) ≤ τ(0)`
  for all small `ε`), then `I(η) ≥ 0` for every admissible `η` (`JacobiIndexFormNonneg`).
  Proof: the `ε⁴` expansion, from `|√(1 + u) - 1 - u/2| ≤ u²/2` for `u ≥ -1`.
* `hawking_penrose_incomplete_of_compact_time_level_maximal`: GR-45.6 with the second-variation
  hypothesis `hSecondVariation` replaced by local maximality of proper time of every segment of a
  complete maximizing geodesic in this model.

Not covered: the derivation of the quadratic Fermi form from a general Lorentzian metric; curves
that are not graphs over the geodesic's proper-time parameter (nearby timelike curves can be so
reparametrized, not formalized); more than one transverse direction; null geodesics.
-/

namespace Coelestis.GeneralRelativity

open Set Filter Topology MeasureTheory
open scoped Interval

/-- Proper time on `[a, c]` of the curve `t ↦ (t, ε η(t))` in the quadratic Fermi model
`ds² = -(1 + k(t) x²) dt² + dx²`, with `η'` the derivative of `η` off its break points. -/
noncomputable def jacobiProperTime (k : ℝ → ℝ) (a c : ℝ) (η η' : ℝ → ℝ) (ε : ℝ) : ℝ :=
  ∫ t in a..c, Real.sqrt (1 + k t * (ε * η t) ^ 2 - (ε * η' t) ^ 2)

/-- The geodesic `x = 0` locally maximizes proper time on `[a, c]` among the admissible
one-parameter variations: for each admissible `η`, `τ(ε) ≤ τ(0)` for all small `ε`. -/
def JacobiProperTimeLocalMax (k : ℝ → ℝ) (a c : ℝ) : Prop :=
  ∀ η η' : ℝ → ℝ, JacobiAdmissibleVariation a c η η' →
    ∀ᶠ ε in 𝓝 (0 : ℝ), jacobiProperTime k a c η η' ε ≤ jacobiProperTime k a c η η' 0

/-- Second variation formula (scalar model): the first variation of proper time vanishes,
`τ'(0) = 0`, and the second variation is minus the index form, `τ''(0) = -I(η)`. -/
theorem jacobiProperTime_deriv_deriv {k : ℝ → ℝ} (hk : Continuous k) {a c : ℝ}
    (hac : a < c) {η η' : ℝ → ℝ} (hAdm : JacobiAdmissibleVariation a c η η') :
    deriv (jacobiProperTime k a c η η') 0 = 0 ∧
      deriv (deriv (jacobiProperTime k a c η η')) 0 = -jacobiIndexForm k a c η η' := by
  sorry

/-- Local maximality of proper time among admissible variations forces the index form to be
nonnegative (second-order necessary condition). -/
theorem jacobiIndexFormNonneg_of_properTimeLocalMax {k : ℝ → ℝ} (hk : Continuous k) {a c : ℝ}
    (hac : a < c) (hMax : JacobiProperTimeLocalMax k a c) : JacobiIndexFormNonneg k a c := by
  sorry

/-- GR-45.6 with the second-variation condition derived: every segment of a complete maximizing
geodesic locally maximizes proper time among piecewise `C¹` fixed-endpoint variations in the
quadratic Fermi model, which forces the index form to be nonnegative. The causal-line extraction
`hLine` remains an explicit input. -/
theorem hawking_penrose_incomplete_of_compact_time_level_maximal {M G : Type*}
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
    (hMaximal : ∀ g, complete g → maximizing g →
      ∀ a c, a < c → JacobiProperTimeLocalMax (tidal g) a c) :
    ∃ g, maximizing g ∧ ¬ complete g := by
  sorry

end Coelestis.GeneralRelativity
