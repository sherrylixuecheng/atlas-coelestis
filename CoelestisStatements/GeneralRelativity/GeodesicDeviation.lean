import Lightlike.Spacetime.RiemannSymmetry

/-!
# GR-19 · Geodesic deviation (Jacobi) equation

A smooth one-parameter family of geodesics `x(t, s)` in a pseudo-Riemannian manifold with its
Levi-Civita connection has tangent `T = ∂x/∂t` and deviation vector `J = ∂x/∂s`. The Jacobi
equation is `D_t D_t J = −R(J, T) T`.

**Setting (one coordinate chart).** The manifold is an open set `U ⊆ ℝⁿ` with a coordinate metric
`g` (`Lightlike.IsCoordMetric g U`: smooth, symmetric and invertible on `U`; any signature). The
Christoffel symbols `Γ^k_{ij} = ½ g^{kl}(∂_i g_{lj} + ∂_j g_{li} − ∂_l g_{ij})` and the Riemann
tensor `R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} − ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} − Γ^ρ_{νλ} Γ^λ_{μσ}` are
Lightlike's `christoffel` and `riemann` (Carroll's conventions). In this convention
`(R(X, Y) Z)^ρ = R^ρ_{σμν} Z^σ X^μ Y^ν` with `R(X, Y) = ∇_X ∇_Y − ∇_Y ∇_X − ∇_{[X,Y]}`, so
`−R(J, T) T` has components `−R^ρ_{σμν} T^σ J^μ T^ν`, which is the catalogue's sign.

The family is a map `F : ℝ × ℝ → ℝⁿ`, `F (t, s) = x(t, s)`, of class `C³` on an open parameter
set `Ω` with values in `U`. Along the family, `(D_t V)^k = ∂_t V^k + Γ^k_{ij}(x) T^i V^j` and
`(D_s V)^k = ∂_s V^k + Γ^k_{ij}(x) J^i V^j` (`covDt`, `covDs`), with partial derivatives taken
along the coordinate lines. Each `t`-curve is a geodesic: `D_t T = 0` on `Ω`, which is
`ẍ^k + Γ^k_{ij} ẋ^i ẋ^j = 0`.

**Results.**
* `covDs_tangentT_eq_covDt_deviationJ` (GR-19.1): `D_s T = D_t J` for a `C²` family
  (equality of mixed partials and symmetry of `Γ`).
* `covDt_covDs_sub_covDs_covDt` (GR-19.2): for a `C²` field `V` along a `C²` family,
  `D_t D_s V − D_s D_t V = R(T, J) V`, i.e. `R^ρ_{σμν} V^σ T^μ J^ν`.
* `jacobi_equation` (GR-19.3): for a `C³` family of geodesics,
  `D_t D_t J = −R(J, T) T` at every point of `Ω`.

**Proof sketch.** `D_t D_t J = D_t D_s T` (19.1 holds on the open set `Ω`), and
`D_t D_s T = D_s D_t T + R(T, J) T = R(T, J) T` (19.2 and the geodesic equation). Antisymmetry of
`R` in its last two indices turns `R(T, J) T` into `−R(J, T) T`. The commutator is a direct
coordinate computation: the chain rule for `Γ ∘ x`, symmetry of second derivatives of `C²`
functions (Mathlib's `ContDiffAt.isSymmSndFDerivAt`) and reindexing of finite sums.

**Not covered.** The statement is in one chart: no manifold-level covariant derivative along a
map, no tensoriality under chart changes, no existence of geodesic families or Jacobi fields,
and no Newtonian tidal-tensor limit. Smoothness of the family is assumed (`C³`), not derived.
-/

open Lightlike Filter Topology
open scoped ContDiff

noncomputable section

namespace Coelestis.GeneralRelativity

variable {n : ℕ}

/-- Velocity of the curves of the family: `T^k(t, s) = ∂x^k/∂t`. -/
def tangentT (F : ℝ × ℝ → Fin n → ℝ) (p : ℝ × ℝ) : Fin n → ℝ :=
  fun k => deriv (fun τ => F (τ, p.2) k) p.1

/-- Deviation vector of the family: `J^k(t, s) = ∂x^k/∂s`. -/
def deviationJ (F : ℝ × ℝ → Fin n → ℝ) (p : ℝ × ℝ) : Fin n → ℝ :=
  fun k => deriv (fun σ => F (p.1, σ) k) p.2

/-- Covariant derivative along the `t`-curves: `(D_t V)^k = ∂V^k/∂t + Γ^k_{ij}(x) T^i V^j`. -/
def covDt (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (F V : ℝ × ℝ → Fin n → ℝ)
    (p : ℝ × ℝ) : Fin n → ℝ :=
  fun k => deriv (fun τ => V (τ, p.2) k) p.1 +
    ∑ i, ∑ j, christoffel g k i j (F p) * tangentT F p i * V p j

/-- Covariant derivative along the `s`-curves: `(D_s V)^k = ∂V^k/∂s + Γ^k_{ij}(x) J^i V^j`. -/
def covDs (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (F V : ℝ × ℝ → Fin n → ℝ)
    (p : ℝ × ℝ) : Fin n → ℝ :=
  fun k => deriv (fun σ => V (p.1, σ) k) p.2 +
    ∑ i, ∑ j, christoffel g k i j (F p) * deviationJ F p i * V p j

/-- **Torsion-freeness along the family**: `D_s T = D_t J`. -/
theorem covDs_tangentT_eq_covDt_deviationJ {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} (hg : IsCoordMetric g U) {F : ℝ × ℝ → Fin n → ℝ} {p : ℝ × ℝ}
    (hFamily : ContDiffAt ℝ 2 F p) (hInChart : F p ∈ U) :
    covDs g F (tangentT F) p = covDt g F (deviationJ F) p := by
  sorry

/-- **Commutator of covariant derivatives along the family**: `D_t D_s V − D_s D_t V = R(T, J) V`,
with components `R^ρ_{σμν} V^σ T^μ J^ν`. -/
theorem covDt_covDs_sub_covDs_covDt {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} (hg : IsCoordMetric g U) {F V : ℝ × ℝ → Fin n → ℝ} {p : ℝ × ℝ}
    (hFamily : ContDiffAt ℝ 2 F p) (hField : ContDiffAt ℝ 2 V p) (hInChart : F p ∈ U) :
    covDt g F (covDs g F V) p - covDs g F (covDt g F V) p =
      fun ρ => ∑ σ, ∑ μ, ∑ ν, riemann g ρ σ μ ν (F p) * V p σ * tangentT F p μ *
        deviationJ F p ν := by
  sorry

/-- **Jacobi (geodesic deviation) equation** `D_t D_t J = −R(J, T) T` in a chart. -/
theorem jacobi_equation {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin n → ℝ)}
    (hg : IsCoordMetric g U) {F : ℝ × ℝ → Fin n → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hSmooth : ContDiffOn ℝ 3 F Ω) (hMaps : ∀ q ∈ Ω, F q ∈ U)
    (hGeodesic : ∀ q ∈ Ω, covDt g F (tangentT F) q = 0) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    covDt g F (covDt g F (deviationJ F)) p =
      fun ρ => -∑ σ, ∑ μ, ∑ ν, riemann g ρ σ μ ν (F p) * tangentT F p σ *
        deviationJ F p μ * tangentT F p ν := by
  sorry

end Coelestis.GeneralRelativity
