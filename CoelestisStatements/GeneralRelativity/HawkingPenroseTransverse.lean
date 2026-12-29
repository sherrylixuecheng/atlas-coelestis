import CoelestisStatements.GeneralRelativity.HawkingPenroseSecondVariation
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace
import PseudoRiemannian.ToMathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# GR-45 · Hawking–Penrose compact level with `m = n - 1` transverse directions

Setting. A timelike geodesic of an `n`-dimensional spacetime, parametrized by proper time `t`, in
Fermi coordinates `(t, x)`, `x ∈ ℝ^m`, `m = n - 1` (signature `(-, +, …, +)`). Model assumption, as
in the scalar case (`HawkingPenroseSecondVariation`): the metric is taken to second order in `x`,

`ds² = -(1 + ⟨K(t) x, x⟩) dt² + |dx|²`,

where `K(t)` is the tidal tensor `K_ab = R_{a c b d} T^c T^d` on the orthogonal complement of the
tangent `T`, a symmetric `m × m` matrix (`Matrix (Fin m) (Fin m) ℝ`). Its Jacobi equation along
`x = 0` is the matrix equation `Y'' + K Y = 0`. Then:

* `tr K = R_ab T^a T^b`, so the timelike convergence condition reads `tr K ≥ 0`;
* the generic condition `T_[a R_b]cd[e T_f] T^c T^d ≠ 0` at a point reads `K(t₀) ≠ 0`.

Variations: `t ↦ (t, ε η(t))` with `η : ℝ → ℝ^m` whose components are piecewise `C¹` fixed-endpoint
fields (`VecAdmissibleVariation`, componentwise the scalar class `JacobiAdmissibleVariation`).
Proper time `τ(ε) = ∫ √(1 + ⟨K εη, εη⟩ - |εη'|²)` (`vecProperTime`), index form
`I(η) = ∫ (|η'|² - ⟨K η, η⟩)` (`vecIndexForm`).

What changes against the scalar chain.
* Second variation: the integrand is again `√(1 - ε² f)` with `f = |η'|² - ⟨Kη, η⟩`, so the scalar
  expansion and differentiation lemmas (`jacobi_sqrt_integral_expansion`,
  `jacobi_sqrt_integral_hasDerivAt`) apply unchanged; only boundedness and measurability of `f` are
  new (`vecAdmissible_integrand_bounded`, reusing the scalar lemma componentwise).
  `vecProperTime_deriv_deriv`: `τ'(0) = 0`, `τ''(0) = -I(η)`;
  `vecIndexFormNonneg_of_properTimeLocalMax`: local maximality gives `I ≥ 0`.
* Focusing: with several directions `⟨K e, e⟩` may change sign, so the scalar focusing argument
  (which needs `k ≥ 0`) does not restrict to a single direction. Summing the index form over an
  orthonormal frame, `Σ_i I(f e_i) = m ∫ f'² - ∫ f² tr K`, uses only `tr K ≥ 0`; this sum is made
  `O(1/L)` by a trapezoid `f` of ramp length `L`. The generic condition enters at second order:
  the trial fields `η_i = f e_i + s χ S e_i` (`S = K(t₀)`, `χ` a `C¹` bump near `t₀` where `f = 1`)
  add `-s ∫ χ (tr(K S) + tr(Sᵀ K)) + O(s²)`, a fixed negative amount for small `s > 0`, since
  `tr(K(t₀) S) = tr(Sᵀ S) > 0`. This is the variational counterpart of shear generation in the
  Raychaudhuri equation; the matrix Riccati / Raychaudhuri equation for `θ = tr(Y'Y⁻¹)` and the
  existence of conjugate points of `Y'' + K Y = 0` are not needed and not formalized here.
  `vec_indexForm_neg_of_generic`: `K` continuous symmetric, `tr K ≥ 0`, `K(t₀) ≠ 0` ⇒ some segment
  carries an admissible `η` with `I(η) < 0`.
* `hawking_penrose_incomplete_of_compact_time_level_transverse`: the dimension-`n` form of GR-45.9;
  incompleteness from causal-line extraction `hLine`, continuity and symmetry of the tidal tensor,
  `tr K ≥ 0`, `K ≠ 0` somewhere, and local maximality of proper time on segments of complete
  maximizing geodesics in this model. It calls the host GR-45.2 directly.

Not covered: derivation of the quadratic Fermi form from a general Lorentzian metric (higher Fermi
terms enter at order `ε³`, not formalized); non-graph variations; null geodesics; causal-line
extraction `hLine`.
-/

namespace Coelestis.GeneralRelativity

open Set Filter Topology MeasureTheory Matrix
open scoped Interval Manifold ContDiff

variable {m : ℕ}

/-- The index form `∫_a^c (|η'|² - ⟨K η, η⟩)` of a vector transverse variation `η` with
derivative `η'`, for a tidal tensor `K(t)`. -/
noncomputable def vecIndexForm (K : ℝ → Matrix (Fin m) (Fin m) ℝ) (a c : ℝ)
    (η η' : ℝ → Fin m → ℝ) : ℝ :=
  ∫ t in a..c, (η' t ⬝ᵥ η' t - (K t *ᵥ η t) ⬝ᵥ η t)

/-- Vector variations whose components are piecewise `C¹` fixed-endpoint fields on `[a, c]`. -/
def VecAdmissibleVariation (a c : ℝ) (η η' : ℝ → Fin m → ℝ) : Prop :=
  ∀ i, JacobiAdmissibleVariation a c (fun t => η t i) (fun t => η' t i)

/-- The vector index form is nonnegative on every admissible variation of `[a, c]`. -/
def VecIndexFormNonneg (K : ℝ → Matrix (Fin m) (Fin m) ℝ) (a c : ℝ) : Prop :=
  ∀ η η' : ℝ → Fin m → ℝ, VecAdmissibleVariation a c η η' → 0 ≤ vecIndexForm K a c η η'

/-- Proper time on `[a, c]` of the curve `t ↦ (t, ε η(t))` in the quadratic Fermi model
`ds² = -(1 + ⟨K(t) x, x⟩) dt² + |dx|²`. -/
noncomputable def vecProperTime (K : ℝ → Matrix (Fin m) (Fin m) ℝ) (a c : ℝ)
    (η η' : ℝ → Fin m → ℝ) (ε : ℝ) : ℝ :=
  ∫ t in a..c, Real.sqrt (1 + (K t *ᵥ (ε • η t)) ⬝ᵥ (ε • η t) - (ε • η' t) ⬝ᵥ (ε • η' t))

/-- The geodesic `x = 0` locally maximizes proper time on `[a, c]` among the admissible vector
variations: for each admissible `η`, `τ(ε) ≤ τ(0)` for all small `ε`. -/
def VecProperTimeLocalMax (K : ℝ → Matrix (Fin m) (Fin m) ℝ) (a c : ℝ) : Prop :=
  ∀ η η' : ℝ → Fin m → ℝ, VecAdmissibleVariation a c η η' →
    ∀ᶠ ε in 𝓝 (0 : ℝ), vecProperTime K a c η η' ε ≤ vecProperTime K a c η η' 0

/-- Second variation formula with `m` transverse directions: `τ'(0) = 0` and `τ''(0) = -I(η)`. -/
theorem vecProperTime_deriv_deriv {K : ℝ → Matrix (Fin m) (Fin m) ℝ} (hK : Continuous K)
    {a c : ℝ} (hac : a < c) {η η' : ℝ → Fin m → ℝ} (hAdm : VecAdmissibleVariation a c η η') :
    deriv (vecProperTime K a c η η') 0 = 0 ∧
      deriv (deriv (vecProperTime K a c η η')) 0 = -vecIndexForm K a c η η' := by
  sorry

/-- Local maximality of proper time among admissible vector variations forces the vector index
form to be nonnegative (second-order necessary condition, `m` transverse directions). -/
theorem vecIndexFormNonneg_of_properTimeLocalMax {K : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hK : Continuous K) {a c : ℝ} (hac : a < c) (hMax : VecProperTimeLocalMax K a c) :
    VecIndexFormNonneg K a c := by
  sorry

/-- The explicit trapezoid-plus-bump trial fields have closed-piece `C¹` coordinates.
The focusing estimate is the original GR-45 argument by Claude Opus 5.5 medium.
The closed-piece regularity is supplied by GPT-6.2 Sol medium for use in GR-14. -/
theorem vec_indexForm_neg_of_generic_closed_pieces {K : ℝ → Matrix (Fin m) (Fin m) ℝ} (hK : Continuous K)
    (hSymm : ∀ t, (K t)ᵀ = K t) (hConvergence : ∀ t, 0 ≤ trace (K t))
    (hGeneric : ∃ t₀, K t₀ ≠ 0) :
    ∃ a c, a < c ∧ ∃ η η' : ℝ → Fin m → ℝ, VecAdmissibleVariation a c η η' ∧
      (∀ i, IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t => η t i) a c) ∧
      vecIndexForm K a c η η' < 0 := by
  sorry

/-- Focusing with `m` transverse directions (convergence `tr K ≥ 0` and the generic condition
`K(t₀) ≠ 0`): some segment carries an admissible vector variation with negative index form. -/
theorem vec_indexForm_neg_of_generic {K : ℝ → Matrix (Fin m) (Fin m) ℝ} (hK : Continuous K)
    (hSymm : ∀ t, (K t)ᵀ = K t) (hConvergence : ∀ t, 0 ≤ trace (K t))
    (hGeneric : ∃ t₀, K t₀ ≠ 0) :
    ∃ a c, a < c ∧ ∃ η η' : ℝ → Fin m → ℝ, VecAdmissibleVariation a c η η' ∧
      vecIndexForm K a c η η' < 0 := by
  sorry

/-- Hawking–Penrose incompleteness from a compact time level with `m = n - 1` transverse
directions (dimension-`n` form of GR-45.9): continuity and symmetry of the tidal tensor,
the convergence condition `tr K ≥ 0` and the generic condition `K ≠ 0` somewhere along complete
geodesics, and local maximality of proper time of every segment of a complete maximizing geodesic
in the quadratic Fermi model, with the causal-line extraction `hLine` as the remaining input. -/
theorem hawking_penrose_incomplete_of_compact_time_level_transverse {M G : Type*}
    [TopologicalSpace M] {chronological : M → M → Prop} {time : M → ℝ}
    (hTime : Continuous time) (axis : ℝ → M) (hAxis : Continuous axis)
    (hCoordinate : ∀ t, time (axis t) = t)
    (hOrdered : ∀ s t, s < t → chronological (axis s) (axis t))
    (hCompact : IsCompact (time ⁻¹' {0}))
    (complete maximizing : G → Prop) (tidal : G → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (hLine : CompactTimeBottleneck chronological (time ⁻¹' {0}) → ∃ g, maximizing g)
    (hContinuous : ∀ g, complete g → Continuous (tidal g))
    (hSymmetric : ∀ g, complete g → ∀ t, (tidal g t)ᵀ = tidal g t)
    (hConvergence : ∀ g, complete g → ∀ t, 0 ≤ trace (tidal g t))
    (hGeneric : ∀ g, complete g → ∃ t, tidal g t ≠ 0)
    (hMaximal : ∀ g, complete g → maximizing g →
      ∀ a c, a < c → VecProperTimeLocalMax (tidal g) a c) :
    ∃ g, maximizing g ∧ ¬ complete g := by
  sorry


end Coelestis.GeneralRelativity
