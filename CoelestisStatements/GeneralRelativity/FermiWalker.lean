import Lightlike.Spacetime.RiemannSymmetry

/-!
# GR-24 · Fermi–Walker transport and Fermi normal coordinates along a timelike curve

An observer moving on a timelike worldline `γ` with velocity `u` (`g(u, u) = -1`, signature
`(-,+,…,+)`) and acceleration `a = D_τ u` carries a non-rotating frame by **Fermi–Walker transport**
`D_τ V = g(a, V) u − g(u, V) a`. The transport preserves inner products and carries `u` into
itself. **Fermi normal coordinates** `(τ, x^i)` are built from such a tetrad: the worldline is the
time axis, the tetrad is the coordinate basis on it and the straight spatial lines `s ↦ (τ, s ξ)`
are geodesics. On the worldline the metric is Minkowski, its first derivatives are fixed by the
acceleration and the rotation of the triad, and its spatial second derivatives by the Riemann
tensor (Manasse–Misner):
`g_{00} = -(1 + a·x)² − R_{0k0l} x^k x^l`, `g_{0i} = -(2/3) R_{0kil} x^k x^l`,
`g_{ij} = δ_{ij} − (1/3) R_{ikjl} x^k x^l`, up to cubic order.

**Setting (one coordinate chart).** An open set `U ⊆ ℝⁿ` with a coordinate metric `g`
(`Lightlike.IsCoordMetric g U`: smooth, symmetric and invertible on `U`), Lightlike's
`christoffel`, `riemann` and `riemannLower` (Carroll's conventions, `R_{ρσμν} = g_{ρλ} R^λ_{σμν}`)
and `eta n = diag(-1, 1, …, 1)`. A curve is a map `γ : ℝ → ℝⁿ` on an open connected parameter set
`I` with values in `U`; `(D_τ V)^k = dV^k/dτ + Γ^k_{ij}(γ) u^i V^j` (`worldlineCovD`).
`fermiWalkerOp` is the operator above; it presupposes the normalisation `g(u, u) = -1`, which is
a hypothesis wherever it is used.

The Fermi chart (`IsFermiChart g U I Ω τ₀`) is characterised by: the worldline is
`τ ↦ (τ, 0, …, 0)`, `τ ∈ I`; the coordinate vectors along it satisfy `D_τ ∂_j = F(∂_j) + Ω ∂_j`
with a rotation `Ω(τ)` that is antisymmetric for `g` and kills `u = ∂_0` (`Ω = 0`: Fermi–Walker
tetrad); they are orthonormal at one instant `τ₀`; and for every spatial `ξ` (`ξ⁰ = 0`) the line
`s ↦ (τ, s ξ)` satisfies the geodesic equation `Γ^μ_{ij} ξ^i ξ^j = 0` for `s` near `0`.

**Results.**
* `fermiWalker_preserves_metricInner` (GR-24.1): Fermi–Walker transported `V`, `W` have constant
  `g(V, W)` (no normalisation needed: `F` is `g`-antisymmetric, `fermiWalkerOp_antisymm`; metric
  compatibility along the curve is `hasDerivAt_metricInner`; the version with a rotation is
  `metricInner_const_of_rotatingTransport`).
* `metricInner_accel_velocity` (GR-24.2): `g(a, u) = 0` when `g(u, u) = -1`.
* `velocity_isFermiWalkerTransported` (GR-24.3): `u` itself is Fermi–Walker transported.
* `fermiWalker_unique` (GR-24.4): along a `C²` curve, Fermi–Walker transport is a linear ODE
  with locally Lipschitz coefficients, so two transported fields that agree once agree on `I`.
* `fermiWalker_eq_velocity` (GR-24.5): the transport of `u(τ₀)` is `u(τ)`: the tangent stays
  tangent.
* `IsFermiChart.metric_eq_eta` (GR-24.6): `g = η` on the whole worldline.
* `IsFermiChart.metric_firstDeriv` (GR-24.7): on the worldline `∂_0 g_{μν} = 0`,
  `∂_k g_{00} = -2 a_k`, `∂_k g_{0j} = Ω_{jk}`, `∂_k g_{ij} = 0` (spatial `i, j, k`).
* `IsFermiChart.metric_secondDeriv` (GR-24.8): for a Fermi–Walker tetrad (`Ω = 0`) and spatial
  `i, j, k, l`, `∂_k∂_l g_{00} = -2 a_k a_l − 2 R_{0k0l}`,
  `∂_k∂_l g_{0i} = -(2/3)(R_{0kil} + R_{0lik})`, `∂_k∂_l g_{ij} = -(1/3)(R_{ikjl} + R_{iljk})`.

**Proof sketch.** Metric compatibility `∂_m g_{ij} = Γ_{imj} + Γ_{jmi}` gives
`d/dτ g(V, W) = g(DV, W) + g(V, DW)`, which vanishes for `g`-antisymmetric transport. The
tangent satisfies `F(u) = g(a, u) u − g(u, u) a = a = D_τ u`. Uniqueness: the transport is
`dV/dτ = M(τ) V` with continuous `M` (`C²` curve), so Mathlib's ODE uniqueness gives local
agreement and connectedness of `I` spreads it. In the Fermi chart, `g = η` on the axis follows
from the orthonormality at `τ₀` and preservation; the geodesic lines give `Γ^μ_{ij} = 0` and,
differentiating in `s` and polarising the cubic form, `∂_{(k}Γ^μ_{ij)} = 0`, hence
`∂_k Γ^μ_{ij} = -(R^μ_{ijk} + R^μ_{jik})/3`; the tetrad law fixes `Γ^μ_{0j}`, and
`R^μ_{lk0}` gives `∂_k Γ^μ_{0l}`. Second derivatives of `g` follow by differentiating metric
compatibility once more and using the symmetries of `R_{ρσμν}` (Lightlike).

**Not covered.** Everything is in one chart: no manifold-level transport or chart independence.
Existence of Fermi–Walker transport (a linear ODE) and of Fermi normal coordinates (via the
exponential map along the worldline) is not proved: the chart is characterised by hypotheses.
Mixed time–space second derivatives `∂_0∂_k g`, second derivatives with a rotating triad, and
terms of cubic and higher order are not treated. Signature enters only through `g(u, u) = -1`
and `g = η` on the worldline.
-/

/-!
# Fermi–Walker transport in a coordinate chart (GR-24)

For a smooth symmetric invertible coordinate metric, the Levi-Civita formula gives a
metric-compatible derivative along a curve. With `g(u,u) = -1`, the operator
`F(v) = g(a,v)u - g(u,v)a` is metric-antisymmetric. Thus two differentiable fields
obeying `Dₜ V = F(V)` have constant inner product on an open connected parameter interval.
For a twice differentiable unit curve, metric compatibility also gives `g(a,u) = 0`,
so its velocity obeys the transport equation. The proofs use coordinate derivatives and
the Christoffel formula. The Lorentzian interpretation takes signature `(-,+,…)`.
For a supplied Fermi chart, the metric on the axis and its first derivatives are also
determined from tetrad transport and spatial coordinate geodesics. The chart construction
and the second-order metric expansion are outside this file.
-/

open Lightlike Filter Topology Set
open scoped ContDiff Matrix

noncomputable section

namespace Coelestis.GeneralRelativity

variable {n : ℕ}

/-- Metric inner product `g_x(v, w) = g_{ij}(x) v^i w^j` at a chart point `x`. -/
def metricInner (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x v w : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, g x i j * v i * w j

/-- Coordinate velocity `u^k(t) = dγ^k/dt` of a curve in the chart. -/
def worldlineVelocity (γ : ℝ → Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun k => deriv (fun τ => γ τ k) t

/-- Covariant derivative along a curve: `(D_t V)^k = dV^k/dt + Γ^k_{ij}(γ) u^i V^j`. -/
def worldlineCovD (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (γ V : ℝ → Fin n → ℝ) (t : ℝ) :
    Fin n → ℝ :=
  fun k => deriv (fun τ => V τ k) t +
    ∑ i, ∑ j, christoffel g k i j (γ t) * worldlineVelocity γ t i * V t j

/-- Covariant acceleration `a = D_t u` of a curve. -/
def worldlineAccel (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (γ : ℝ → Fin n → ℝ) (t : ℝ) :
    Fin n → ℝ :=
  worldlineCovD g γ (worldlineVelocity γ) t

/-- Fermi–Walker operator for a curve with `g(u, u) = -1` (signature `(-,+,…,+)`):
`F(v) = g(a, v) u − g(u, v) a`. -/
def fermiWalkerOp (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (γ : ℝ → Fin n → ℝ) (t : ℝ)
    (v : Fin n → ℝ) : Fin n → ℝ :=
  metricInner g (γ t) (worldlineAccel g γ t) v • worldlineVelocity γ t -
    metricInner g (γ t) (worldlineVelocity γ t) v • worldlineAccel g γ t

/-- `V` is Fermi–Walker transported along `γ` on `I`: `D_t V = g(a, V) u − g(u, V) a`. -/
def IsFermiWalkerTransported (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (γ V : ℝ → Fin n → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, worldlineCovD g γ V t = fermiWalkerOp g γ t (V t)

/-- The Fermi–Walker operator is antisymmetric for the metric:
`g(F v, w) + g(v, F w) = 0`. -/
theorem fermiWalkerOp_antisymm {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {γ : ℝ → Fin n → ℝ} {t : ℝ} (hsymm : (g (γ t))ᵀ = g (γ t)) (v w : Fin n → ℝ) :
    metricInner g (γ t) (fermiWalkerOp g γ t v) w +
      metricInner g (γ t) v (fermiWalkerOp g γ t w) = 0 := by
  sorry

/-- **Metric compatibility along a curve**: `d/dt g(V, W) = g(D_t V, W) + g(V, D_t W)`. -/
theorem hasDerivAt_metricInner {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin n → ℝ)}
    (hg : IsCoordMetric g U) {γ V W : ℝ → Fin n → ℝ} {t : ℝ} (hInChart : γ t ∈ U)
    (hCurve : ∀ k, DifferentiableAt ℝ (fun τ => γ τ k) t)
    (hV : ∀ k, DifferentiableAt ℝ (fun τ => V τ k) t)
    (hW : ∀ k, DifferentiableAt ℝ (fun τ => W τ k) t) :
    HasDerivAt (fun τ => metricInner g (γ τ) (V τ) (W τ))
      (metricInner g (γ t) (worldlineCovD g γ V t) (W t) +
        metricInner g (γ t) (V t) (worldlineCovD g γ W t)) t := by
  sorry

/-- Fermi–Walker transport with an extra linear term `Ω(t)`: `D_t V = F(V) + Ω V`.
`Ω = 0` is Fermi–Walker transport. Metric antisymmetry is imposed separately in the
preservation theorem. A spatial rotation also requires `Ω u = 0`. -/
def IsRotatingFermiTransported (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (γ : ℝ → Fin n → ℝ) (Ω : ℝ → Matrix (Fin n) (Fin n) ℝ) (V : ℝ → Fin n → ℝ)
    (I : Set ℝ) : Prop :=
  ∀ t ∈ I, worldlineCovD g γ V t = fermiWalkerOp g γ t (V t) + Ω t *ᵥ V t

/-- Transport by `F + Ω` with `Ω` antisymmetric for the metric preserves `g(V, W)` along a curve
on an open connected parameter set. -/
theorem metricInner_const_of_rotatingTransport {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} (hg : IsCoordMetric g U) {γ V W : ℝ → Fin n → ℝ} {I : Set ℝ}
    (hIOpen : IsOpen I) (hIConn : IsPreconnected I) (hMaps : ∀ t ∈ I, γ t ∈ U)
    (hCurve : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => γ τ k) t)
    (hVDiff : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => V τ k) t)
    (hWDiff : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => W τ k) t)
    {Ω : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hRotAntisymm : ∀ t ∈ I, ∀ v w : Fin n → ℝ,
      metricInner g (γ t) (Ω t *ᵥ v) w + metricInner g (γ t) v (Ω t *ᵥ w) = 0)
    (hV : IsRotatingFermiTransported g γ Ω V I) (hW : IsRotatingFermiTransported g γ Ω W I)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ I) (ht₁ : t₁ ∈ I) :
    metricInner g (γ t₀) (V t₀) (W t₀) = metricInner g (γ t₁) (V t₁) (W t₁) := by
  sorry

/-- **Fermi–Walker transport preserves inner products**: if `V` and `W` are Fermi–Walker
transported along `γ` on an open connected `I`, then `g(V, W)` is constant on `I`. -/
theorem fermiWalker_preserves_metricInner {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} (hg : IsCoordMetric g U) {γ V W : ℝ → Fin n → ℝ} {I : Set ℝ}
    (hIOpen : IsOpen I) (hIConn : IsPreconnected I) (hMaps : ∀ t ∈ I, γ t ∈ U)
    (hCurve : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => γ τ k) t)
    (hVDiff : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => V τ k) t)
    (hWDiff : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => W τ k) t)
    (hV : IsFermiWalkerTransported g γ V I) (hW : IsFermiWalkerTransported g γ W I)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ I) (ht₁ : t₁ ∈ I) :
    metricInner g (γ t₀) (V t₀) (W t₀) = metricInner g (γ t₁) (V t₁) (W t₁) := by
  sorry

/-- For a curve with `g(u, u) = -1`, the acceleration is orthogonal to the velocity. -/
theorem metricInner_accel_velocity {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} (hg : IsCoordMetric g U) {γ : ℝ → Fin n → ℝ} {I : Set ℝ}
    (hIOpen : IsOpen I) (hMaps : ∀ t ∈ I, γ t ∈ U)
    (hCurve : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => γ τ k) t)
    (hVelocity : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => worldlineVelocity γ τ k) t)
    (hUnit : ∀ t ∈ I, metricInner g (γ t) (worldlineVelocity γ t) (worldlineVelocity γ t) = -1)
    {t : ℝ} (ht : t ∈ I) :
    metricInner g (γ t) (worldlineAccel g γ t) (worldlineVelocity γ t) = 0 := by
  sorry

/-- **The tangent is Fermi–Walker transported**: for a curve parametrised by proper time
(`g(u, u) = -1`), `D_t u = g(a, u) u − g(u, u) a`. -/
theorem velocity_isFermiWalkerTransported {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} (hg : IsCoordMetric g U) {γ : ℝ → Fin n → ℝ} {I : Set ℝ}
    (hIOpen : IsOpen I) (hMaps : ∀ t ∈ I, γ t ∈ U)
    (hCurve : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => γ τ k) t)
    (hVelocity : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => worldlineVelocity γ τ k) t)
    (hUnit : ∀ t ∈ I, metricInner g (γ t) (worldlineVelocity γ t) (worldlineVelocity γ t) = -1) :
    IsFermiWalkerTransported g γ (worldlineVelocity γ) I := by
  sorry

/-- Coordinate basis vector `∂_j`. -/
def coordBasisVec (j : Fin n) : Fin n → ℝ := Pi.single j 1

section Fermi

variable [NeZero n]

/-- The worldline as the time axis of the chart: `τ ↦ (τ, 0, …, 0)`. -/
def fermiAxis (τ : ℝ) : Fin n → ℝ := Pi.single 0 τ

/-- **Fermi normal coordinates** along the worldline `τ ↦ (τ, 0, …, 0)`, `τ ∈ I`: the coordinate
basis on the axis is a tetrad transported by Fermi–Walker transport plus a rotation `Ω`
(`Ω = 0`: Fermi–Walker tetrad), orthonormal at one instant `τ₀`, and the spatial coordinate lines
`s ↦ (τ, s ξ)` (`ξ⁰ = 0`) are geodesics near the axis. -/
structure IsFermiChart (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (U : Set (Fin n → ℝ))
    (I : Set ℝ) (Ω : ℝ → Matrix (Fin n) (Fin n) ℝ) (τ₀ : ℝ) : Prop where
  coordMetric : IsCoordMetric g U
  isOpen_param : IsOpen I
  isPreconnected_param : IsPreconnected I
  base_mem : τ₀ ∈ I
  axis_mem : ∀ τ ∈ I, fermiAxis τ ∈ U
  orthonormal_base : g (fermiAxis τ₀) = eta n
  tetrad_transport : ∀ j, IsRotatingFermiTransported g fermiAxis Ω (fun _ => coordBasisVec j) I
  rotation_antisymm : ∀ τ ∈ I, ∀ v w : Fin n → ℝ,
    metricInner g (fermiAxis τ) (Ω τ *ᵥ v) w + metricInner g (fermiAxis τ) v (Ω τ *ᵥ w) = 0
  rotation_velocity : ∀ τ ∈ I, Ω τ *ᵥ coordBasisVec 0 = 0
  spatial_geodesic : ∀ τ ∈ I, ∀ ξ : Fin n → ℝ, ξ 0 = 0 → ∀ᶠ s in 𝓝 (0 : ℝ), ∀ μ,
    ∑ i, ∑ j, christoffel g μ i j (fermiAxis τ + s • ξ) * ξ i * ξ j = 0

variable {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin n → ℝ)} {I : Set ℝ}
  {Ω : ℝ → Matrix (Fin n) (Fin n) ℝ} {τ₀ : ℝ}

/-- **The metric is Minkowski on the worldline**: `g_{μν}(τ, 0) = η_{μν}` for all `τ ∈ I`. -/
theorem IsFermiChart.metric_eq_eta (hF : IsFermiChart g U I Ω τ₀) {τ : ℝ} (hτ : τ ∈ I) :
    g (fermiAxis τ) = eta n := by
  sorry

/-- Spatial Christoffel coefficients vanish on the Fermi axis. -/
theorem IsFermiChart.christoffel_spatial (hF : IsFermiChart g U I Ω τ₀) {τ : ℝ} (hτ : τ ∈ I)
    (μ : Fin n) {i j : Fin n} (hi : i ≠ 0) (hj : j ≠ 0) :
    christoffel g μ i j (fermiAxis τ) = 0 := by
  sorry

/-- Proof auxiliary · The time row of the rotation matrix satisfies the Fermi-axis condition. -/
theorem IsFermiChart.rotation_time_row (hF : IsFermiChart g U I Ω τ₀) {τ : ℝ} (hτ : τ ∈ I)
    (k : Fin n) : Ω τ 0 k = 0 := by
  sorry

/-- Time-index Christoffel coefficients on the Fermi axis. -/
theorem IsFermiChart.christoffel_time_eq (hF : IsFermiChart g U I Ω τ₀) {τ : ℝ} (hτ : τ ∈ I)
    (k j : Fin n) :
    christoffel g k 0 j (fermiAxis τ) =
      etaDiag j * worldlineAccel g fermiAxis τ j * coordBasisVec 0 k -
        eta n 0 j * worldlineAccel g fermiAxis τ k + Ω τ k j := by
  sorry

theorem IsFermiChart.accel_time (hF : IsFermiChart g U I Ω τ₀) {τ : ℝ} (hτ : τ ∈ I) :
    worldlineAccel g fermiAxis τ 0 = 0 := by
  sorry

/-- Proof auxiliary · Time component of the time–space Christoffel coefficient. -/
theorem IsFermiChart.christoffel_time_time_space (hF : IsFermiChart g U I Ω τ₀) {τ : ℝ}
    (hτ : τ ∈ I) {k : Fin n} (hk : k ≠ 0) :
    christoffel g 0 0 k (fermiAxis τ) = worldlineAccel g fermiAxis τ k := by
  sorry

/-- Proof auxiliary · Spatial component of the time–space Christoffel coefficient. -/
theorem IsFermiChart.christoffel_space_time_space (hF : IsFermiChart g U I Ω τ₀) {τ : ℝ}
    (hτ : τ ∈ I) {m k : Fin n} (hm : m ≠ 0) (hk : k ≠ 0) :
    christoffel g m 0 k (fermiAxis τ) = Ω τ m k := by
  sorry

/-- **First derivatives of the metric on the worldline** in Fermi coordinates: the time
derivatives vanish; `∂_k g_{00} = -2 a_k`, `∂_k g_{0j} = Ω_{jk}` (rotation of the spatial triad)
and `∂_k g_{ij} = 0` for spatial `i, j, k`. -/
theorem IsFermiChart.metric_firstDeriv (hF : IsFermiChart g U I Ω τ₀) {τ : ℝ} (hτ : τ ∈ I) :
    (∀ μ ν, pd 0 (fun y => g y μ ν) (fermiAxis τ) = 0) ∧
    (∀ k, k ≠ 0 → pd k (fun y => g y 0 0) (fermiAxis τ) = -2 * worldlineAccel g fermiAxis τ k) ∧
    (∀ j k, j ≠ 0 → k ≠ 0 → pd k (fun y => g y 0 j) (fermiAxis τ) = Ω τ j k) ∧
    (∀ i j k, i ≠ 0 → j ≠ 0 → k ≠ 0 → pd k (fun y => g y i j) (fermiAxis τ) = 0) := by
  sorry

/-- Formalization result · Cyclic transverse Christoffel derivative identity on the Fermi axis. -/
theorem IsFermiChart.pd_christoffel_cyclic (hF : IsFermiChart g U I Ω τ₀) {τ : ℝ} (hτ : τ ∈ I)
    (μ : Fin n) {k i j : Fin n} (hk : k ≠ 0) (hi : i ≠ 0) (hj : j ≠ 0) :
    pd k (christoffel g μ i j) (fermiAxis τ) + pd i (christoffel g μ j k) (fermiAxis τ) +
      pd j (christoffel g μ k i) (fermiAxis τ) = 0 := by
  sorry

/-- Transverse Christoffel derivatives in terms of curvature on the Fermi axis. -/
theorem IsFermiChart.pd_christoffel_spatial (hF : IsFermiChart g U I Ω τ₀) {τ : ℝ} (hτ : τ ∈ I)
    (μ : Fin n) {k i j : Fin n} (hk : k ≠ 0) (hi : i ≠ 0) (hj : j ≠ 0) :
    pd k (christoffel g μ i j) (fermiAxis τ) =
      -(riemann g μ i j k (fermiAxis τ) + riemann g μ j i k (fermiAxis τ)) / 3 := by
  sorry

/-- **Second derivatives of the metric on the worldline** in Fermi normal coordinates built from
a Fermi–Walker (non-rotating) tetrad, for spatial `i, j, k, l`:
`∂_k ∂_l g_{00} = -2 a_k a_l - 2 R_{0k0l}`,
`∂_k ∂_l g_{0i} = -(2/3)(R_{0kil} + R_{0lik})`,
`∂_k ∂_l g_{ij} = -(1/3)(R_{ikjl} + R_{iljk})`,
the Hessians of `g_{00} = -(1 + a·x)² - R_{0k0l} x^k x^l`, `g_{0i} = -(2/3) R_{0kil} x^k x^l` and
`g_{ij} = δ_{ij} - (1/3) R_{ikjl} x^k x^l`. -/
theorem IsFermiChart.metric_secondDeriv (hF : IsFermiChart g U I 0 τ₀) {τ : ℝ} (hτ : τ ∈ I)
    {k l : Fin n} (hk : k ≠ 0) (hl : l ≠ 0) :
    pd k (pd l (fun y => g y 0 0)) (fermiAxis τ) =
        -2 * worldlineAccel g fermiAxis τ k * worldlineAccel g fermiAxis τ l -
          2 * riemannLower g 0 k 0 l (fermiAxis τ) ∧
    (∀ i, i ≠ 0 → pd k (pd l (fun y => g y 0 i)) (fermiAxis τ) =
        -(2 / 3) * (riemannLower g 0 k i l (fermiAxis τ) +
          riemannLower g 0 l i k (fermiAxis τ))) ∧
    (∀ i j, i ≠ 0 → j ≠ 0 → pd k (pd l (fun y => g y i j)) (fermiAxis τ) =
        -(1 / 3) * (riemannLower g i k j l (fermiAxis τ) +
          riemannLower g i l j k (fermiAxis τ))) := by
  sorry

end Fermi

/-- **Uniqueness of Fermi–Walker transport**: two Fermi–Walker transported fields along a `C²`
curve on an open connected `I` that agree at one instant agree on `I`. -/
theorem fermiWalker_unique {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} (hg : IsCoordMetric g U) {γ V W : ℝ → Fin n → ℝ} {I : Set ℝ}
    (hIOpen : IsOpen I) (hIConn : IsPreconnected I) (hMaps : ∀ t ∈ I, γ t ∈ U)
    (hSmooth : ContDiffOn ℝ 2 γ I)
    (hVDiff : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => V τ k) t)
    (hWDiff : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => W τ k) t)
    (hV : IsFermiWalkerTransported g γ V I) (hW : IsFermiWalkerTransported g γ W I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hInit : V t₀ = W t₀) : ∀ t ∈ I, V t = W t := by
  sorry

/-- **Fermi–Walker transport keeps the tangent tangent**: along a `C²` curve with
`g(u, u) = -1`, a Fermi–Walker transported field equal to the velocity at one instant equals the
velocity at every instant of the open connected `I`. -/
theorem fermiWalker_eq_velocity {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} (hg : IsCoordMetric g U) {γ V : ℝ → Fin n → ℝ} {I : Set ℝ}
    (hIOpen : IsOpen I) (hIConn : IsPreconnected I) (hMaps : ∀ t ∈ I, γ t ∈ U)
    (hSmooth : ContDiffOn ℝ 2 γ I)
    (hUnit : ∀ t ∈ I, metricInner g (γ t) (worldlineVelocity γ t) (worldlineVelocity γ t) = -1)
    (hVDiff : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => V τ k) t)
    (hV : IsFermiWalkerTransported g γ V I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hInit : V t₀ = worldlineVelocity γ t₀) : ∀ t ∈ I, V t = worldlineVelocity γ t := by
  sorry

end Coelestis.GeneralRelativity
