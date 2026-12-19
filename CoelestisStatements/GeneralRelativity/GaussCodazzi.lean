import Lightlike.GR.Einstein
import Lightlike.Spacetime.RiemannSymmetry

/-!
# GR-23 · Gauss–Codazzi equations and the ADM constraints

A spacelike hypersurface `Σ` of a Lorentzian manifold carries the induced metric `h_{ij}` and the
extrinsic curvature `K_{ij}`. The Gauss equation expresses the tangential ambient curvature through
the intrinsic curvature of `h` and a quadratic term in `K`; the Codazzi equation expresses the
mixed normal–tangential ambient curvature through spatial covariant derivatives of `K`.
Contracting them gives `2 G(n, n) = R(h) + K² − K_{ij}K^{ij}` and
`G(n, e_i) = D_i K − D_j K^j_i`; with the Einstein equations `G = 8π T` these are the
Hamiltonian and momentum constraints of Arnowitt, Deser and Misner.

**Setting (one Gaussian normal chart).** Spacetime coordinates are `x = (t, y) ∈ ℝ^{n+1}`
(index `0` is time, `Fin.succ i` the spatial index `i`) on an open set `U`. The metric is
`g = −dt² + h_{ij}(t, y) dy^i dy^j` (`gaussianNormalMetric h`: lapse `1`, shift `0`), with
`h` smooth, symmetric and invertible on `U` (`IsSpatialMetricFamily h U`). The hypersurfaces are
the slices `t = const`; their unit normal is `n = ∂_t` (`g(n, n) = −1`), and the induced metric on
the slice through `(t, y)` is `y ↦ h(t, y)` (`sliceMetric h t`). When `h` is positive definite
`g` is Lorentzian and the slices are spacelike; the identities below hold for any nondegenerate
`h`, so positivity is not assumed. Curvature is Lightlike's coordinate `christoffel`,
`riemann`, `ricci`, `scalarCurvature` and `einsteinTensor` (Carroll's conventions,
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} − …`), for the spacetime metric and for each slice metric alike.

**Conventions.** Extrinsic curvature with the MTW/ADM sign `K_{ij} = −∇_i n_j = −½ ∂_t h_{ij}`
(`extrinsicCurvature`), `K = h^{ij} K_{ij}`, `K_{ij}K^{ij} = h^{ik} h^{jl} K_{ij} K_{kl}`.
`D_k K_{ij} = ∂_k K_{ij} − Γ^m_{ki} K_{mj} − Γ^m_{kj} K_{im}` with the slice's Christoffel
symbols (`spatialCovDerivK`). Matter: `ρ = T(n, n) = T_{00}` and `j_i = −T(n, e_i) = −T_{0i}`
for the covariant stress tensor `T_{μν}` (MTW's `j_i = −γ^μ_i T_{μν} n^ν` for symmetric `T`).

**Results.** At every point `(t, y) ∈ U`:
* `gaussianNormal_christoffel` (GR-23.1): `Γ^0_{00} = Γ^0_{0i} = Γ^i_{00} = 0`,
  `Γ^0_{ij} = −K_{ij}`, `Γ^i_{0j} = −K^i_j` and `Γ^i_{jk} = ³Γ^i_{jk}` (slice Christoffel symbol).
* `gauss_equation` (GR-23.2): `⁴R^i_{jkl} = ³R^i_{jkl} + K^i_k K_{jl} − K^i_l K_{jk}`.
* `codazzi_equation` (GR-23.3): `⁴R^0_{jkl} = D_l K_{jk} − D_k K_{jl}`
  (equivalently `R_{0jkl} = D_k K_{jl} − D_l K_{jk}`).
* `einsteinTensor_normal_normal` (GR-23.4): `2 G_{00} = ³R + K² − K_{ij}K^{ij}`.
* `einsteinTensor_normal_spatial` (GR-23.5): `G_{0i} = h^{jk}(D_i K_{jk} − D_j K_{ki})`.
* `hamiltonian_constraint` (GR-23.6): if `G_{μν} = 8π T_{μν}` at the point, then
  `³R + K² − K_{ij}K^{ij} = 16π ρ`.
* `momentum_constraint` (GR-23.7): under the same hypothesis,
  `h^{jk}(D_k K_{ji} − D_i K_{jk}) = 8π j_i`, i.e. `D_j K^j_i − D_i K = 8π j_i`.

**Proof sketch.** The block form of `g` gives `g^{00} = −1`, `g^{0i} = 0`, `g^{ij} = h^{ij}`,
hence the Christoffel table (GR-23.1). Spatial partial derivatives of spacetime quantities at
`(t, y)` equal partial derivatives along the slice (chain rule for `y ↦ (t, y)`), so the
spatial-derivative part of `⁴R` is the slice's and the remaining `Γ^0`/`Γ^i_0` products are the
`K K` terms (Gauss) or the connection terms of `D K` (Codazzi). For the contractions, the
`R_{0i0j}` terms in `R_{00}` and in `h^{ij}R_{ij}` cancel by the antisymmetries of `R_{ρσμν}`
(Lightlike's `riemannLower_antisymm_first` and `riemann_antisymm_last`), leaving the doubly
contracted Gauss equation; `R^0_{00i} = 0` and raising with `h` turn `R_{0i}` into the contracted
Codazzi equation.

For spatially flat FLRW with smooth scale factor `a`, the ADM sign convention gives
`K_{ij} = −a a′ δ_{ij}`. At points with `a ≠ 0`, contracting the same equations gives
`G_{00} = 3(a′/a)²` and hence the first Friedmann equation under the pointwise Einstein equation.

**Not covered.** Only the Gaussian normal chart (lapse 1, shift 0) is treated: no general
lapse–shift 3+1 chart, no coordinate-free hypersurface geometry, no existence of Gaussian normal
coordinates near a hypersurface, and no chart independence. The momentum constraint is stated
with one free lower index and with `D_i K` written as `h^{jk} D_i K_{jk}`; that this equals
`∂_i K` and the raised form `D_j(K^{ij} − h^{ij}K) = 8π j^i` (metric compatibility of `D`) are not
formalized. The ADM evolution equations, the Hamiltonian formulation and well-posedness of the
constraint problem are not covered.

Catalogue: GR-23.
-/

open Lightlike Matrix
open scoped ContDiff

noncomputable section

namespace Coelestis.GeneralRelativity

variable {n : ℕ}

/-- The metric `−dt² + h_{ij}(t, y) dy^i dy^j` of a Gaussian normal chart on `ℝ^{n+1}`: entry
`(0, 0)` is `−1`, the mixed entries vanish and the spatial block is `h`. -/
def gaussianNormalMetric (h : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (Matrix.vecCons (Matrix.vecCons (-1) 0) fun i => Matrix.vecCons 0 (h x i))

/-- `h` is a smooth family of spatial metrics on the open set `U ⊆ ℝ^{n+1}`: smooth, symmetric
and invertible at every point of `U` (signature not imposed). -/
structure IsSpatialMetricFamily (h : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (Fin (n + 1) → ℝ)) : Prop where
  isOpen : IsOpen U
  symm : ∀ x ∈ U, (h x)ᵀ = h x
  isUnit_det : ∀ x ∈ U, IsUnit (h x).det
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => h x i j) U

/-- The induced metric on the slice `t = const`: `y ↦ h(t, y)`. -/
def sliceMetric (h : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
  fun y => h (Fin.cons t y)

/-- Extrinsic curvature of the slices, MTW/ADM sign: `K_{ij} = −½ ∂_t h_{ij}`. -/
def extrinsicCurvature (h : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (x : Fin (n + 1) → ℝ) : ℝ :=
  -(1 / 2) * pd 0 (fun z => h z i j) x

/-- Spatial covariant derivative `D_k K_{ij}` on the slice `t = const`, at the slice point `y`. -/
def spatialCovDerivK (h : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (k i j : Fin n)
    (y : Fin n → ℝ) : ℝ :=
  pd k (fun z => extrinsicCurvature h i j (Fin.cons t z)) y
    - ∑ m, christoffel (sliceMetric h t) m k i y * extrinsicCurvature h m j (Fin.cons t y)
    - ∑ m, christoffel (sliceMetric h t) m k j y * extrinsicCurvature h i m (Fin.cons t y)

/-- Mean curvature (trace) `K = h^{ij} K_{ij}`. -/
def traceK (h : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i, ∑ j, (h x)⁻¹ i j * extrinsicCurvature h i j x

/-- `K_{ij} K^{ij} = h^{ik} h^{jl} K_{ij} K_{kl}`. -/
def normSqK (h : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l,
    (h x)⁻¹ i k * (h x)⁻¹ j l * extrinsicCurvature h i j x * extrinsicCurvature h k l x

/-- The block matrix `diag(−1, H)` on `Fin (n + 1)`. -/
def blk (H : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (Matrix.vecCons (Matrix.vecCons (-1) 0) fun i => Matrix.vecCons 0 (H i))

/-- The slice through `t` as an open subset of `ℝⁿ`. -/
def sliceSet (U : Set (Fin (n + 1) → ℝ)) (t : ℝ) : Set (Fin n → ℝ) :=
  {z | (Fin.cons t z : Fin (n + 1) → ℝ) ∈ U}

variable {h : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin (n + 1) → ℝ)}

/-- **Christoffel symbols of a Gaussian normal chart** (GR-23.1). -/
theorem gaussianNormal_christoffel (hh : IsSpatialMetricFamily h U) {t : ℝ} {y : Fin n → ℝ}
    (hx : (Fin.cons t y : Fin (n + 1) → ℝ) ∈ U) :
    christoffel (gaussianNormalMetric h) 0 0 0 (Fin.cons t y) = 0 ∧
    (∀ j : Fin n, christoffel (gaussianNormalMetric h) 0 0 j.succ (Fin.cons t y) = 0) ∧
    (∀ i : Fin n, christoffel (gaussianNormalMetric h) i.succ 0 0 (Fin.cons t y) = 0) ∧
    (∀ i j : Fin n, christoffel (gaussianNormalMetric h) 0 i.succ j.succ (Fin.cons t y) =
      -extrinsicCurvature h i j (Fin.cons t y)) ∧
    (∀ i j : Fin n, christoffel (gaussianNormalMetric h) i.succ 0 j.succ (Fin.cons t y) =
      -∑ m, (h (Fin.cons t y))⁻¹ i m * extrinsicCurvature h m j (Fin.cons t y)) ∧
    (∀ i j k : Fin n, christoffel (gaussianNormalMetric h) i.succ j.succ k.succ (Fin.cons t y) =
      christoffel (sliceMetric h t) i j k y) := by
  sorry

/-- **Gauss equation** (GR-23.2): `⁴R^i_{jkl} = ³R^i_{jkl} + K^i_k K_{jl} − K^i_l K_{jk}`. -/
theorem gauss_equation (hh : IsSpatialMetricFamily h U) {t : ℝ} {y : Fin n → ℝ}
    (hx : (Fin.cons t y : Fin (n + 1) → ℝ) ∈ U) (i j k l : Fin n) :
    riemann (gaussianNormalMetric h) i.succ j.succ k.succ l.succ (Fin.cons t y) =
      riemann (sliceMetric h t) i j k l y +
        ∑ m, (h (Fin.cons t y))⁻¹ i m *
          (extrinsicCurvature h m k (Fin.cons t y) * extrinsicCurvature h j l (Fin.cons t y) -
            extrinsicCurvature h m l (Fin.cons t y) * extrinsicCurvature h j k (Fin.cons t y)) := by
  sorry

/-- **Codazzi equation** (GR-23.3): `⁴R^0_{jkl} = D_l K_{jk} − D_k K_{jl}`. -/
theorem codazzi_equation (hh : IsSpatialMetricFamily h U) {t : ℝ} {y : Fin n → ℝ}
    (hx : (Fin.cons t y : Fin (n + 1) → ℝ) ∈ U) (j k l : Fin n) :
    riemann (gaussianNormalMetric h) 0 j.succ k.succ l.succ (Fin.cons t y) =
      spatialCovDerivK h t l j k y - spatialCovDerivK h t k j l y := by
  sorry

section Contract

variable (hh : IsSpatialMetricFamily h U) {t : ℝ} {y : Fin n → ℝ}
  (hx : (Fin.cons t y : Fin (n + 1) → ℝ) ∈ U)

include hh hx

/-- **Doubly contracted Gauss equation** (GR-23.4): `2 G(n, n) = ³R + K² − K_{ij}K^{ij}`. -/
theorem einsteinTensor_normal_normal :
    2 * einsteinTensor (gaussianNormalMetric h) 0 0 (Fin.cons t y) =
      scalarCurvature (sliceMetric h t) y + traceK h (Fin.cons t y) ^ 2 -
        normSqK h (Fin.cons t y) := by
  sorry

/-- **Contracted Codazzi equation** (GR-23.5): `G(n, e_i) = h^{jk}(D_i K_{jk} − D_j K_{ki})`. -/
theorem einsteinTensor_normal_spatial (i : Fin n) :
    einsteinTensor (gaussianNormalMetric h) 0 i.succ (Fin.cons t y) =
      ∑ j, ∑ k, (h (Fin.cons t y))⁻¹ j k *
        (spatialCovDerivK h t i j k y - spatialCovDerivK h t j k i y) := by
  sorry

/-- **Hamiltonian constraint** (GR-23.6): with `G_{μν} = 8π T_{μν}` at the point and
`ρ = T_{00}`, `³R + K² − K_{ij}K^{ij} = 16π ρ`. -/
theorem hamiltonian_constraint (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hEinstein : ∀ μ ν, einsteinTensor (gaussianNormalMetric h) μ ν (Fin.cons t y) =
      8 * Real.pi * T μ ν) :
    scalarCurvature (sliceMetric h t) y + traceK h (Fin.cons t y) ^ 2 -
        normSqK h (Fin.cons t y) = 16 * Real.pi * T 0 0 := by
  sorry

/-- **Momentum constraint** (GR-23.7): with `G_{μν} = 8π T_{μν}` at the point and
`j_i = −T_{0i}`, `h^{jk}(D_k K_{ji} − D_i K_{jk}) = 8π j_i`. -/
theorem momentum_constraint (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hEinstein : ∀ μ ν, einsteinTensor (gaussianNormalMetric h) μ ν (Fin.cons t y) =
      8 * Real.pi * T μ ν) (i : Fin n) :
    ∑ j, ∑ k, (h (Fin.cons t y))⁻¹ j k *
        (spatialCovDerivK h t k j i y - spatialCovDerivK h t i j k y) =
      8 * Real.pi * (-T 0 i.succ) := by
  sorry

end Contract

/-- The FLRW spatial metric `a(t)² δ_{ij}` in three dimensions. -/
def flrw (a : ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (a (x 0) ^ 2) • 1

lemma flrw_extrinsicCurvature {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (i j : Fin 3)
    (x : Fin 4 → ℝ) :
    extrinsicCurvature (flrw a) i j x = -(a (x 0) * deriv a (x 0)) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  sorry

lemma flrw_traceK {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {x : Fin 4 → ℝ} (hx : a (x 0) ≠ 0) :
    traceK (flrw a) x = -3 * (deriv a (x 0) / a (x 0)) := by
  sorry

lemma flrw_normSqK {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {x : Fin 4 → ℝ} (hx : a (x 0) ≠ 0) :
    normSqK (flrw a) x = 3 * (deriv a (x 0) / a (x 0)) ^ 2 := by
  sorry

theorem flrw_einstein_00 {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {t : ℝ} (ht : a t ≠ 0)
    (y : Fin 3 → ℝ) :
    einsteinTensor (gaussianNormalMetric (flrw a)) 0 0 (Fin.cons t y) =
      3 * (deriv a t / a t) ^ 2 := by
  sorry

theorem flrw_friedmann {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {t : ℝ} (ht : a t ≠ 0)
    (y : Fin 3 → ℝ) (T : Matrix (Fin 4) (Fin 4) ℝ)
    (hEinstein : ∀ μ ν, einsteinTensor (gaussianNormalMetric (flrw a)) μ ν (Fin.cons t y) =
      8 * Real.pi * T μ ν) :
    (deriv a t / a t) ^ 2 = 8 * Real.pi / 3 * T 0 0 := by
  sorry

end Coelestis.GeneralRelativity
