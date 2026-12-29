import CoelestisStatements.GeneralRelativity.HawkingPenroseTransverse

/-!
# GR-45 · Hawking–Penrose compact level along null geodesics (screen space, `m = n - 2`)

Setting. An affinely parametrized null geodesic of an `n`-dimensional spacetime with tangent `k`.
Its screen space (the quotient `k^⊥ / ℝ k`) has dimension `m = n - 2`. Model assumption, the null
counterpart of the quadratic Fermi model of `HawkingPenroseTransverse`: in null coordinates
`(u, v, x)`, `x ∈ ℝ^m`, along the generator `x = 0, v = 0` (affine parameter `u`), the metric is taken
to second order in `x`,

`ds² = -2 du dv - ⟨K(u) x, x⟩ du² + |dx|²`,

where `K(u)` is the screen tidal tensor `K_ab = R_{a c b d} k^c k^d` (symmetric, `m × m`). Its Jacobi
equation along `x = 0` is `Y'' + K Y = 0`; `tr K = R_ab k^a k^b`, so the null convergence condition
reads `tr K ≥ 0`, and the null generic condition `k_[a R_b]cd[e k_f] k^c k^d ≠ 0` at a point reads
`K(u₀) ≠ 0`. Higher terms of the expansion in `x` are not formalized.

Index form. On screen variations `η` (components piecewise `C¹`, fixed ends: `VecAdmissibleVariation`)
the null index form `I(η) = ∫ (|η'|² - ⟨K η, η⟩)` is the round-4 `vecIndexForm` with `m = n - 2`.
The negative index form is therefore round-4 `vec_indexForm_neg_of_generic` (GR-45.12) at
`m = n - 2`; it is not restated. New here: `vec_indexForm_neg_of_generic_long`, every segment
containing a fixed one carries a negative variation (extension by zero, `vecIndexForm_extend`).

Model of maximizing (`NullScreenAchronal`). Curves of the family `u ↦ (u, v(u), ε η(u))` from
`(a, 0, 0)`. Such a curve is future-directed causal iff `2 v' ≥ ε² (|η'|² - ⟨K η, η⟩)` where
differentiable (`NullFamilyCausal`). A segment `[a, c]` of the generator counts as maximizing when,
for each admissible `η` and all small `ε`, no causal curve of the family meets the generator at
`u = c` strictly earlier (`v(c) < 0`) than the geodesic itself. This is the model reading of
"`q = (c, 0, 0)` is not in the chronological future of `p = (a, 0, 0)`"; that a causal curve reaching
`(c, v < 0, 0)` followed by the null segment along `∂_v` can be deformed into a timelike curve is not
formalized here. The fastest causal curve of the family (`nullFamily_fastest`) has
`v(c) = ε² I(η) / 2`, so the model condition forces `I ≥ 0`
(`vecIndexFormNonneg_of_nullScreenAchronal`).

`hawking_penrose_incomplete_of_compact_time_level_null`: the null form of GR-45.13. It calls the
host GR-45.2 directly, with `G` indexing inextendible null geodesics.

Not covered: derivation of the quadratic null Fermi form from a general Lorentzian metric;
non-graph variations; the deformation of a broken null curve into a timelike one; causal-line
extraction `hLine`.
-/

namespace Coelestis.GeneralRelativity

open Set Filter Topology MeasureTheory Matrix
open scoped Interval

variable {m : ℕ}

/-- The curve `u ↦ (u, v(u), ε η(u))` of the null quadratic model, started at `v(a) = 0`, is
future-directed causal on `[a, c]`: `2 v' ≥ |ε η'|² - ⟨K ε η, ε η⟩` off finitely many points. -/
def NullFamilyCausal (K : ℝ → Matrix (Fin m) (Fin m) ℝ) (a c : ℝ) (η η' : ℝ → Fin m → ℝ)
    (ε : ℝ) (v v' : ℝ → ℝ) : Prop :=
  ContinuousOn v (Icc a c) ∧ v a = 0 ∧
    ∃ B : Finset ℝ, ∀ t ∈ Ioo a c, t ∉ B → HasDerivAt v (v' t) t ∧
      (ε • η' t) ⬝ᵥ (ε • η' t) - (K t *ᵥ (ε • η t)) ⬝ᵥ (ε • η t) ≤ 2 * v' t

/-- The null segment `[a, c]` is maximizing in the model: for each admissible screen variation and
all small `ε`, no causal curve of the family reaches the generator at `u = c` before `v = 0`. -/
def NullScreenAchronal (K : ℝ → Matrix (Fin m) (Fin m) ℝ) (a c : ℝ) : Prop :=
  ∀ η η' : ℝ → Fin m → ℝ, VecAdmissibleVariation a c η η' →
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v v' : ℝ → ℝ, NullFamilyCausal K a c η η' ε v v' → 0 ≤ v c

/-- Focusing on long segments: under convergence `tr K ≥ 0` and the generic condition
`K(t₀) ≠ 0`, every segment containing a fixed segment `[a₀, c₀]` carries an admissible variation
with negative index form. With `m = n - 2` this is the null (screen-space) statement. -/
theorem vec_indexForm_neg_of_generic_long {K : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hK : Continuous K) (hSymm : ∀ t, (K t)ᵀ = K t) (hConvergence : ∀ t, 0 ≤ trace (K t))
    (hGeneric : ∃ t₀, K t₀ ≠ 0) :
    ∃ a₀ c₀, a₀ < c₀ ∧ ∀ a c, a ≤ a₀ → c₀ ≤ c → ∃ η η' : ℝ → Fin m → ℝ,
      VecAdmissibleVariation a c η η' ∧ vecIndexForm K a c η η' < 0 := by
  sorry

/-- Second-order necessary condition along a null geodesic in the quadratic model: a maximizing
null segment (`NullScreenAchronal`) has nonnegative index form on screen variations. -/
theorem vecIndexFormNonneg_of_nullScreenAchronal {K : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hK : Continuous K) {a c : ℝ} (hac : a < c) (hAchronal : NullScreenAchronal K a c) :
    VecIndexFormNonneg K a c := by
  sorry

/-- Hawking–Penrose incompleteness from a compact time level along null geodesics (null form of
GR-45.13): `G` indexes inextendible null geodesics with screen tidal tensor `screenTidal g`
(`m = n - 2`). Continuity and symmetry of the screen tidal tensor, the null convergence condition
`tr K ≥ 0`, the null generic condition `K ≠ 0` somewhere along complete null geodesics, and
achronality of every segment of a complete maximizing null geodesic in the quadratic model, with
the causal-line extraction `hLine` as the remaining input. -/
theorem hawking_penrose_incomplete_of_compact_time_level_null {M G : Type*}
    [TopologicalSpace M] {chronological : M → M → Prop} {time : M → ℝ}
    (hTime : Continuous time) (axis : ℝ → M) (hAxis : Continuous axis)
    (hCoordinate : ∀ t, time (axis t) = t)
    (hOrdered : ∀ s t, s < t → chronological (axis s) (axis t))
    (hCompact : IsCompact (time ⁻¹' {0}))
    (complete maximizing : G → Prop) (screenTidal : G → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (hLine : CompactTimeBottleneck chronological (time ⁻¹' {0}) → ∃ g, maximizing g)
    (hContinuous : ∀ g, complete g → Continuous (screenTidal g))
    (hSymmetric : ∀ g, complete g → ∀ t, (screenTidal g t)ᵀ = screenTidal g t)
    (hNullConvergence : ∀ g, complete g → ∀ t, 0 ≤ trace (screenTidal g t))
    (hNullGeneric : ∀ g, complete g → ∃ t, screenTidal g t ≠ 0)
    (hAchronal : ∀ g, complete g → maximizing g →
      ∀ a c, a < c → NullScreenAchronal (screenTidal g) a c) :
    ∃ g, maximizing g ∧ ¬ complete g := by
  sorry

end Coelestis.GeneralRelativity
