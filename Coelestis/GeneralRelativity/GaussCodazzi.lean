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

For spatially flat FLRW with smooth scale factor `a`, the ADM sign convention gives
`K_{ij} = −a a′ δ_{ij}`. At points with `a ≠ 0`, contracting the same equations gives
`G_{00} = 3(a′/a)²` and hence the first Friedmann equation under the pointwise Einstein equation.

**Proof sketch.** The block form of `g` gives `g^{00} = −1`, `g^{0i} = 0`, `g^{ij} = h^{ij}`,
hence the Christoffel table (GR-23.1). Spatial partial derivatives of spacetime quantities at
`(t, y)` equal partial derivatives along the slice (chain rule for `y ↦ (t, y)`), so the
spatial-derivative part of `⁴R` is the slice's and the remaining `Γ^0`/`Γ^i_0` products are the
`K K` terms (Gauss) or the connection terms of `D K` (Codazzi). For the contractions, the
`R_{0i0j}` terms in `R_{00}` and in `h^{ij}R_{ij}` cancel by the antisymmetries of `R_{ρσμν}`
(Lightlike's `riemannLower_antisymm_first` and `riemann_antisymm_last`), leaving the doubly
contracted Gauss equation; `R^0_{00i} = 0` and raising with `h` turn `R_{0i}` into the contracted
Codazzi equation.

**Not covered.** Only the Gaussian normal chart (lapse 1, shift 0) is treated: no general
lapse–shift 3+1 chart, no coordinate-free hypersurface geometry, no existence of Gaussian normal
coordinates near a hypersurface, and no chart independence. The momentum constraint is stated
with one free lower index and with `D_i K` written as `h^{jk} D_i K_{jk}`; that this equals
`∂_i K` and the raised form `D_j(K^{ij} − h^{ij}K) = 8π j^i` (metric compatibility of `D`) are not
formalized. The ADM evolution equations, the Hamiltonian formulation and well-posedness of the
constraint problem are not covered.

Catalogue: GR-23.
-/

open Lightlike Matrix Filter Topology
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

/-! ## Block matrices of Gaussian normal form -/

/-- The block matrix `diag(−1, H)` on `Fin (n + 1)`. -/
def blk (H : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (Matrix.vecCons (Matrix.vecCons (-1) 0) fun i => Matrix.vecCons 0 (H i))

@[simp] lemma blk_zero_zero (H : Matrix (Fin n) (Fin n) ℝ) : blk H 0 0 = -1 := by simp [blk]
@[simp] lemma blk_zero_succ (H : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : blk H 0 j.succ = 0 := by
  simp [blk]
@[simp] lemma blk_succ_zero (H : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : blk H i.succ 0 = 0 := by
  simp [blk]
@[simp] lemma blk_succ_succ (H : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    blk H i.succ j.succ = H i j := by
  simp [blk]

private lemma gaussianNormalMetric_eq (h : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (n + 1) → ℝ) : gaussianNormalMetric h x = blk (h x) := rfl

private lemma blk_transpose (A : Matrix (Fin n) (Fin n) ℝ) : (blk A)ᵀ = blk Aᵀ := by
  ext a b
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;> simp

private lemma blk_mul_blk {A B : Matrix (Fin n) (Fin n) ℝ} (hAB : A * B = 1) : blk A * blk B = 1 := by
  ext a b
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero j).symm]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero i]
  · have := congrFun (congrFun hAB i) j
    simp only [Matrix.mul_apply] at this
    simp [Matrix.mul_apply, Fin.sum_univ_succ, this, Matrix.one_apply, Fin.succ_inj]

private lemma blk_inv {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det) : (blk A)⁻¹ = blk A⁻¹ :=
  Matrix.inv_eq_left_inv (blk_mul_blk (Matrix.nonsing_inv_mul _ hA))

/-! ## The chart map `y ↦ (t, y)` -/

private lemma hasFDerivAt_cons (t : ℝ) (y : Fin n → ℝ) :
    HasFDerivAt (fun z : Fin n → ℝ => (Fin.cons t z : Fin (n + 1) → ℝ))
      ((0 : (Fin n → ℝ) →L[ℝ] ℝ).finCons (ContinuousLinearMap.id ℝ (Fin n → ℝ))) y :=
  (hasFDerivAt_const t y).finCons (hasFDerivAt_id y)

private lemma contDiff_cons (t : ℝ) :
    ContDiff ℝ ∞ (fun z : Fin n → ℝ => (Fin.cons t z : Fin (n + 1) → ℝ)) := by
  refine contDiff_pi.2 fun a => ?_
  refine Fin.cases ?_ (fun j => ?_) a
  · simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : Fin n → ℝ => t)
  · simpa using (contDiff_pi.mp contDiff_id j : ContDiff ℝ ∞ fun z : Fin n → ℝ => id z j)

private lemma continuous_cons (t : ℝ) :
    Continuous (fun z : Fin n → ℝ => (Fin.cons t z : Fin (n + 1) → ℝ)) :=
  (contDiff_cons t).continuous

private lemma cons_zero_single (k : Fin n) :
    (Fin.cons (0 : ℝ) (Pi.single k (1 : ℝ)) : Fin (n + 1) → ℝ) = Pi.single k.succ 1 := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a
  · simp [(Fin.succ_ne_zero k).symm]
  · by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]

/-- A spatial partial derivative at `(t, y)` is the partial derivative along the slice. -/
private lemma pd_succ_cons {f : (Fin (n + 1) → ℝ) → ℝ} {t : ℝ} {y : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f (Fin.cons t y)) (k : Fin n) :
    pd k.succ f (Fin.cons t y) = pd k (fun z => f (Fin.cons t z)) y := by
  unfold pd
  have hc := hf.hasFDerivAt.comp y (hasFDerivAt_cons t y)
  rw [show (fun z => f (Fin.cons t z)) = f ∘ (fun z : Fin n → ℝ => (Fin.cons t z : Fin (n + 1) → ℝ))
    from rfl, hc.fderiv]
  rw [← cons_zero_single]
  rfl

lemma pd_neg' {m : ℕ} (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) (k : Fin m) :
    pd k (fun z => -f z) x = -pd k f x := by
  simp [pd]

/-- The slice through `t` as an open subset of `ℝⁿ`. -/
def sliceSet (U : Set (Fin (n + 1) → ℝ)) (t : ℝ) : Set (Fin n → ℝ) :=
  {z | (Fin.cons t z : Fin (n + 1) → ℝ) ∈ U}

variable {h : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin (n + 1) → ℝ)}

lemma IsSpatialMetricFamily.isCoordMetric (hh : IsSpatialMetricFamily h U) :
    IsCoordMetric (gaussianNormalMetric h) U where
  isOpen := hh.isOpen
  symm x hx := by rw [gaussianNormalMetric_eq, blk_transpose, hh.symm x hx]
  isUnit_det x hx := by
    refine Matrix.isUnit_det_of_left_inverse (B := blk (h x)⁻¹) ?_
    rw [gaussianNormalMetric_eq]
    exact blk_mul_blk (Matrix.nonsing_inv_mul _ (hh.isUnit_det x hx))
  smooth a b := by
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · simpa [gaussianNormalMetric_eq] using
        (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Fin (n + 1) → ℝ => (-1 : ℝ)) U)
    · simpa [gaussianNormalMetric_eq] using
        (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Fin (n + 1) → ℝ => (0 : ℝ)) U)
    · simpa [gaussianNormalMetric_eq] using
        (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Fin (n + 1) → ℝ => (0 : ℝ)) U)
    · simpa [gaussianNormalMetric_eq] using hh.smooth i j

lemma IsSpatialMetricFamily.isCoordMetric_slice (hh : IsSpatialMetricFamily h U) (t : ℝ) :
    IsCoordMetric (sliceMetric h t) (sliceSet U t) where
  isOpen := hh.isOpen.preimage (continuous_cons t)
  symm _ hz := hh.symm _ hz
  isUnit_det _ hz := hh.isUnit_det _ hz
  smooth i j := (hh.smooth i j).comp (contDiff_cons t).contDiffOn fun _ hz => hz

lemma IsSpatialMetricFamily.inv_eq (hh : IsSpatialMetricFamily h U) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ U) : (gaussianNormalMetric h x)⁻¹ = blk (h x)⁻¹ := by
  rw [gaussianNormalMetric_eq, blk_inv (hh.isUnit_det x hx)]

lemma IsSpatialMetricFamily.differentiableAt (hh : IsSpatialMetricFamily h U)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ U) (i j : Fin n) :
    DifferentiableAt ℝ (fun z => h z i j) x :=
  differentiableAt_of_contDiffOn (hh.smooth i j) hh.isOpen hx

/-- A function smooth on `U` restricted to the slice agrees with itself near `y`. -/
private lemma slice_mem_nhds (hh : IsSpatialMetricFamily h U) {t : ℝ} {y : Fin n → ℝ}
    (hx : (Fin.cons t y : Fin (n + 1) → ℝ) ∈ U) : sliceSet U t ∈ 𝓝 y :=
  (hh.isOpen.preimage (continuous_cons t)).mem_nhds hx

lemma extrinsicCurvature_symm (hh : IsSpatialMetricFamily h U) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ U) (i j : Fin n) : extrinsicCurvature h i j x = extrinsicCurvature h j i x := by
  have : (fun z => h z i j) =ᶠ[𝓝 x] (fun z => h z j i) :=
    eventually_of_mem (hh.isOpen.mem_nhds hx) fun z hz => by
      show h z i j = h z j i
      rw [← Matrix.transpose_apply (h z) j i, hh.symm z hz]
  simp only [extrinsicCurvature, pd_congr this]

lemma contDiffOn_extrinsicCurvature (hh : IsSpatialMetricFamily h U) (i j : Fin n) :
    ContDiffOn ℝ ∞ (extrinsicCurvature h i j) U :=
  contDiffOn_const.mul (contDiffOn_pd (hh.smooth i j) hh.isOpen 0)

private lemma inv_symm' (hh : IsSpatialMetricFamily h U) {x : Fin (n + 1) → ℝ} (hx : x ∈ U)
    (a b : Fin n) : (h x)⁻¹ a b = (h x)⁻¹ b a := by
  have : ((h x)⁻¹)ᵀ = (h x)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hh.symm x hx]
  conv_rhs => rw [← this]
  rfl

/-! ## Christoffel symbols -/

section Christoffel

variable (hh : IsSpatialMetricFamily h U) {t : ℝ} {y : Fin n → ℝ}
  (hx : (Fin.cons t y : Fin (n + 1) → ℝ) ∈ U)
include hh hx

private lemma chr_000 : christoffel (gaussianNormalMetric h) 0 0 0 (Fin.cons t y) = 0 := by
  simp [christoffel, gaussianNormalMetric_eq, blk_inv (hh.isUnit_det _ hx), Fin.sum_univ_succ,
    pd_const]

private lemma chr_00s (j : Fin n) :
    christoffel (gaussianNormalMetric h) 0 0 j.succ (Fin.cons t y) = 0 := by
  simp [christoffel, gaussianNormalMetric_eq, blk_inv (hh.isUnit_det _ hx), Fin.sum_univ_succ,
    pd_const]

private lemma chr_s00 (i : Fin n) :
    christoffel (gaussianNormalMetric h) i.succ 0 0 (Fin.cons t y) = 0 := by
  simp [christoffel, gaussianNormalMetric_eq, blk_inv (hh.isUnit_det _ hx), Fin.sum_univ_succ,
    pd_const]

private lemma chr_0ss (i j : Fin n) :
    christoffel (gaussianNormalMetric h) 0 i.succ j.succ (Fin.cons t y) =
      -extrinsicCurvature h i j (Fin.cons t y) := by
  simp [christoffel, gaussianNormalMetric_eq, blk_inv (hh.isUnit_det _ hx), Fin.sum_univ_succ,
    pd_const, extrinsicCurvature]

private lemma chr_s0s (i j : Fin n) :
    christoffel (gaussianNormalMetric h) i.succ 0 j.succ (Fin.cons t y) =
      -∑ m, (h (Fin.cons t y))⁻¹ i m * extrinsicCurvature h m j (Fin.cons t y) := by
  simp [christoffel, gaussianNormalMetric_eq, blk_inv (hh.isUnit_det _ hx), Fin.sum_univ_succ,
    pd_const, extrinsicCurvature, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

private lemma chr_sss (i j k : Fin n) :
    christoffel (gaussianNormalMetric h) i.succ j.succ k.succ (Fin.cons t y) =
      christoffel (sliceMetric h t) i j k y := by
  simp only [christoffel, gaussianNormalMetric_eq, blk_inv (hh.isUnit_det _ hx), Fin.sum_univ_succ,
    blk_succ_zero, blk_succ_succ, zero_mul, zero_add, sliceMetric]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pd_succ_cons (hh.differentiableAt hx _ _), pd_succ_cons (hh.differentiableAt hx _ _),
    pd_succ_cons (hh.differentiableAt hx _ _)]

end Christoffel

/-! ## Derivatives along the slice -/

section Slice

variable (hh : IsSpatialMetricFamily h U) {t : ℝ} {y : Fin n → ℝ}
  (hx : (Fin.cons t y : Fin (n + 1) → ℝ) ∈ U)
include hh hx

private lemma chr_symm (a b c : Fin (n + 1)) :
    christoffel (gaussianNormalMetric h) a b c (Fin.cons t y) =
      christoffel (gaussianNormalMetric h) a c b (Fin.cons t y) :=
  (hh.isCoordMetric.eventuallyEq_christoffel_symm hx a b c).self_of_nhds

private lemma slice_chr_symm (a b c : Fin n) :
    christoffel (sliceMetric h t) a b c y = christoffel (sliceMetric h t) a c b y :=
  ((hh.isCoordMetric_slice t).eventuallyEq_christoffel_symm (x := y) hx a b c).self_of_nhds

private lemma differentiableAt_chr (a b c : Fin (n + 1)) :
    DifferentiableAt ℝ (christoffel (gaussianNormalMetric h) a b c) (Fin.cons t y) :=
  differentiableAt_of_contDiffOn (hh.isCoordMetric.contDiffOn_christoffel a b c) hh.isOpen hx

private lemma pd_chr_sss (k i l j : Fin n) :
    pd k.succ (christoffel (gaussianNormalMetric h) i.succ l.succ j.succ) (Fin.cons t y) =
      pd k (christoffel (sliceMetric h t) i l j) y := by
  rw [pd_succ_cons (differentiableAt_chr hh hx _ _ _)]
  exact pd_congr (eventually_of_mem (slice_mem_nhds hh hx) fun _ hz => chr_sss hh hz i l j) k

private lemma pd_chr_0ss (k l j : Fin n) :
    pd k.succ (christoffel (gaussianNormalMetric h) 0 l.succ j.succ) (Fin.cons t y) =
      -pd k (fun z => extrinsicCurvature h l j (Fin.cons t z)) y := by
  rw [pd_succ_cons (differentiableAt_chr hh hx _ _ _), ← pd_neg']
  exact pd_congr (eventually_of_mem (slice_mem_nhds hh hx) fun _ hz => chr_0ss hh hz l j) k

private lemma pd_K_symm (k i j : Fin n) :
    pd k (fun z => extrinsicCurvature h i j (Fin.cons t z)) y =
      pd k (fun z => extrinsicCurvature h j i (Fin.cons t z)) y :=
  pd_congr (eventually_of_mem (slice_mem_nhds hh hx) fun _ hz =>
    extrinsicCurvature_symm hh hz i j) k

lemma spatialCovDerivK_symm (k i j : Fin n) :
    spatialCovDerivK h t k i j y = spatialCovDerivK h t k j i y := by
  have hK := fun a b => extrinsicCurvature_symm hh hx a b
  simp only [spatialCovDerivK, pd_K_symm hh hx k i j]
  have e1 : ∑ m, christoffel (sliceMetric h t) m k i y * extrinsicCurvature h m j (Fin.cons t y) =
      ∑ m, christoffel (sliceMetric h t) m k i y * extrinsicCurvature h j m (Fin.cons t y) :=
    Finset.sum_congr rfl fun m _ => by rw [hK m j]
  have e2 : ∑ m, christoffel (sliceMetric h t) m k j y * extrinsicCurvature h i m (Fin.cons t y) =
      ∑ m, christoffel (sliceMetric h t) m k j y * extrinsicCurvature h m i (Fin.cons t y) :=
    Finset.sum_congr rfl fun m _ => by rw [hK i m]
  rw [e1, e2]
  ring

end Slice

/-! ## Gauss and Codazzi -/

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
      christoffel (sliceMetric h t) i j k y) :=
  ⟨chr_000 hh hx, chr_00s hh hx, chr_s00 hh hx, chr_0ss hh hx, chr_s0s hh hx, chr_sss hh hx⟩

/-- **Gauss equation** (GR-23.2): `⁴R^i_{jkl} = ³R^i_{jkl} + K^i_k K_{jl} − K^i_l K_{jk}`. -/
theorem gauss_equation (hh : IsSpatialMetricFamily h U) {t : ℝ} {y : Fin n → ℝ}
    (hx : (Fin.cons t y : Fin (n + 1) → ℝ) ∈ U) (i j k l : Fin n) :
    riemann (gaussianNormalMetric h) i.succ j.succ k.succ l.succ (Fin.cons t y) =
      riemann (sliceMetric h t) i j k l y +
        ∑ m, (h (Fin.cons t y))⁻¹ i m *
          (extrinsicCurvature h m k (Fin.cons t y) * extrinsicCurvature h j l (Fin.cons t y) -
            extrinsicCurvature h m l (Fin.cons t y) * extrinsicCurvature h j k (Fin.cons t y)) := by
  have e1 : ∀ a b : Fin n, christoffel (gaussianNormalMetric h) a.succ b.succ 0 (Fin.cons t y) =
      -∑ m, (h (Fin.cons t y))⁻¹ a m * extrinsicCurvature h m b (Fin.cons t y) := fun a b => by
    rw [chr_symm hh hx, chr_s0s hh hx]
  simp only [riemann, Fin.sum_univ_succ, pd_chr_sss hh hx, e1, chr_0ss hh hx, chr_sss hh hx,
    extrinsicCurvature_symm hh hx l j, extrinsicCurvature_symm hh hx k j]
  simp only [neg_mul_neg, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
  have e2 : ∀ a b c d : Fin n, ∑ m, (h (Fin.cons t y))⁻¹ a m *
      (extrinsicCurvature h m b (Fin.cons t y) * extrinsicCurvature h c d (Fin.cons t y)) =
      ∑ m, (h (Fin.cons t y))⁻¹ a m * extrinsicCurvature h m b (Fin.cons t y) *
        extrinsicCurvature h c d (Fin.cons t y) :=
    fun a b c d => Finset.sum_congr rfl fun m _ => by ring
  rw [e2, e2]
  ring

/-- **Codazzi equation** (GR-23.3): `⁴R^0_{jkl} = D_l K_{jk} − D_k K_{jl}`. -/
theorem codazzi_equation (hh : IsSpatialMetricFamily h U) {t : ℝ} {y : Fin n → ℝ}
    (hx : (Fin.cons t y : Fin (n + 1) → ℝ) ∈ U) (j k l : Fin n) :
    riemann (gaussianNormalMetric h) 0 j.succ k.succ l.succ (Fin.cons t y) =
      spatialCovDerivK h t l j k y - spatialCovDerivK h t k j l y := by
  have hK := fun a b => extrinsicCurvature_symm hh hx a b
  have e0 : ∀ a : Fin n, christoffel (gaussianNormalMetric h) 0 a.succ 0 (Fin.cons t y) = 0 :=
    fun a => by rw [chr_symm hh hx, chr_00s hh hx]
  simp only [riemann, Fin.sum_univ_succ, pd_chr_0ss hh hx, e0, chr_0ss hh hx, chr_sss hh hx,
    zero_mul, zero_add, sub_zero]
  simp only [spatialCovDerivK, pd_K_symm hh hx l j k, pd_K_symm hh hx k j l]
  have s1 : ∑ m, christoffel (sliceMetric h t) m l k y * extrinsicCurvature h j m (Fin.cons t y) =
      ∑ m, christoffel (sliceMetric h t) m k l y * extrinsicCurvature h j m (Fin.cons t y) :=
    Finset.sum_congr rfl fun m _ => by rw [slice_chr_symm hh hx m l k]
  have s2 : ∀ a b, ∑ m, christoffel (sliceMetric h t) m a j y * extrinsicCurvature h m b (Fin.cons t y) =
      ∑ m, extrinsicCurvature h b m (Fin.cons t y) * christoffel (sliceMetric h t) m a j y :=
    fun a b => Finset.sum_congr rfl fun m _ => by rw [hK m b]; ring
  rw [s1, s2 l k, s2 k l]
  simp only [neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-! ## Contractions -/

lemma riemann_eq_raise {m : ℕ} {g : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    {V : Set (Fin m → ℝ)} (hg : IsCoordMetric g V) {x : Fin m → ℝ} (hx : x ∈ V)
    (a b c d : Fin m) :
    riemann g a b c d x = ∑ l, (g x)⁻¹ a l * riemannLower g l b c d x := by
  simp only [riemannLower, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : (g x)⁻¹ * g x = 1 := Matrix.nonsing_inv_mul _ (hg.isUnit_det x hx)
  calc riemann g a b c d x = ∑ p, ((g x)⁻¹ * g x) a p * riemann g p b c d x := by
        rw [h1]; simp [Matrix.one_apply]
    _ = _ := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by ring

section Contract

variable (hh : IsSpatialMetricFamily h U) {t : ℝ} {y : Fin n → ℝ}
  (hx : (Fin.cons t y : Fin (n + 1) → ℝ) ∈ U)
include hh hx

lemma riemann_zero_raise (b c d : Fin (n + 1)) :
    riemann (gaussianNormalMetric h) 0 b c d (Fin.cons t y) =
      -riemannLower (gaussianNormalMetric h) 0 b c d (Fin.cons t y) := by
  rw [riemann_eq_raise hh.isCoordMetric hx, hh.inv_eq hx]
  simp [Fin.sum_univ_succ]

lemma riemann_succ_raise (m : Fin n) (b c d : Fin (n + 1)) :
    riemann (gaussianNormalMetric h) m.succ b c d (Fin.cons t y) =
      ∑ p, (h (Fin.cons t y))⁻¹ m p *
        riemannLower (gaussianNormalMetric h) p.succ b c d (Fin.cons t y) := by
  rw [riemann_eq_raise hh.isCoordMetric hx, hh.inv_eq hx]
  simp [Fin.sum_univ_succ]

lemma scalarCurvature_gn :
    scalarCurvature (gaussianNormalMetric h) (Fin.cons t y) =
      -ricci (gaussianNormalMetric h) 0 0 (Fin.cons t y) +
        ∑ i, ∑ j, (h (Fin.cons t y))⁻¹ i j *
          ricci (gaussianNormalMetric h) i.succ j.succ (Fin.cons t y) := by
  rw [scalarCurvature, hh.inv_eq hx]
  simp [Fin.sum_univ_succ]

/-- **Doubly contracted Gauss equation** (GR-23.4): `2 G(n, n) = ³R + K² − K_{ij}K^{ij}`. -/
theorem einsteinTensor_normal_normal :
    2 * einsteinTensor (gaussianNormalMetric h) 0 0 (Fin.cons t y) =
      scalarCurvature (sliceMetric h t) y + traceK h (Fin.cons t y) ^ 2 -
        normSqK h (Fin.cons t y) := by
  have hg := hh.isCoordMetric
  have hK : ∀ a b, extrinsicCurvature h a b (Fin.cons t y) =
      extrinsicCurvature h b a (Fin.cons t y) := fun a b => extrinsicCurvature_symm hh hx a b
  have hHs : ∀ a b, (h (Fin.cons t y))⁻¹ a b = (h (Fin.cons t y))⁻¹ b a :=
    fun a b => inv_symm' hh hx a b
  -- `R^0_{000} = 0`
  have r0 : riemann (gaussianNormalMetric h) 0 0 0 0 (Fin.cons t y) = 0 := by
    have := riemann_antisymm_last (gaussianNormalMetric h) 0 0 0 0 (Fin.cons t y)
    linarith
  -- the `R_{0i0j}` terms
  have r1 : ∀ i j : Fin n, riemann (gaussianNormalMetric h) 0 i.succ 0 j.succ (Fin.cons t y) =
      -riemannLower (gaussianNormalMetric h) i.succ 0 j.succ 0 (Fin.cons t y) := fun i j => by
    rw [riemann_zero_raise hh hx, hg.riemannLower_antisymm_first hx,
      riemannLower_antisymm_last]
    ring
  have cancel : ∑ m : Fin n, riemann (gaussianNormalMetric h) m.succ 0 m.succ 0 (Fin.cons t y) =
      ∑ i : Fin n, ∑ j : Fin n, (h (Fin.cons t y))⁻¹ i j *
        riemannLower (gaussianNormalMetric h) i.succ 0 j.succ 0 (Fin.cons t y) := by
    simp only [riemann_succ_raise hh hx]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => by rw [hHs]
  -- Gauss for the spatial Ricci components
  have r3 : ∀ i j : Fin n,
      ∑ m : Fin n, riemann (gaussianNormalMetric h) m.succ i.succ m.succ j.succ (Fin.cons t y) =
      ricci (sliceMetric h t) i j y +
        ∑ m, ∑ p, (h (Fin.cons t y))⁻¹ m p *
          (extrinsicCurvature h p m (Fin.cons t y) * extrinsicCurvature h i j (Fin.cons t y) -
            extrinsicCurvature h p j (Fin.cons t y) * extrinsicCurvature h i m (Fin.cons t y)) :=
    fun i j => by
      simp only [gauss_equation hh hx, Finset.sum_add_distrib, ricci]
  have hRic0 : ricci (gaussianNormalMetric h) 0 0 (Fin.cons t y) =
      ∑ i : Fin n, ∑ j : Fin n, (h (Fin.cons t y))⁻¹ i j *
        riemannLower (gaussianNormalMetric h) i.succ 0 j.succ 0 (Fin.cons t y) := by
    rw [ricci, Fin.sum_univ_succ, r0, zero_add, cancel]
  have hRicS : ∀ i j : Fin n, ricci (gaussianNormalMetric h) i.succ j.succ (Fin.cons t y) =
      -riemannLower (gaussianNormalMetric h) i.succ 0 j.succ 0 (Fin.cons t y) +
        (ricci (sliceMetric h t) i j y +
        ∑ m, ∑ p, (h (Fin.cons t y))⁻¹ m p *
          (extrinsicCurvature h p m (Fin.cons t y) * extrinsicCurvature h i j (Fin.cons t y) -
            extrinsicCurvature h p j (Fin.cons t y) * extrinsicCurvature h i m (Fin.cons t y))) :=
    fun i j => by rw [ricci, Fin.sum_univ_succ, r1, r3]
  have hscal : scalarCurvature (sliceMetric h t) y =
      ∑ i, ∑ j, (h (Fin.cons t y))⁻¹ i j * ricci (sliceMetric h t) i j y := rfl
  have htr : traceK h (Fin.cons t y) ^ 2 =
      ∑ i, ∑ j, (h (Fin.cons t y))⁻¹ i j * ∑ m, ∑ p, (h (Fin.cons t y))⁻¹ m p *
        (extrinsicCurvature h p m (Fin.cons t y) * extrinsicCurvature h i j (Fin.cons t y)) := by
    simp only [traceK, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ => ?_
    rw [hK m p]
    ring
  have hnorm : normSqK h (Fin.cons t y) =
      ∑ i, ∑ j, (h (Fin.cons t y))⁻¹ i j * ∑ m, ∑ p, (h (Fin.cons t y))⁻¹ m p *
        (extrinsicCurvature h p j (Fin.cons t y) * extrinsicCurvature h i m (Fin.cons t y)) := by
    simp only [normSqK, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun p _ => ?_
    rw [hK j p]
    ring
  have key : 2 * einsteinTensor (gaussianNormalMetric h) 0 0 (Fin.cons t y) =
      ricci (gaussianNormalMetric h) 0 0 (Fin.cons t y) + ∑ i, ∑ j, (h (Fin.cons t y))⁻¹ i j *
        ricci (gaussianNormalMetric h) i.succ j.succ (Fin.cons t y) := by
    rw [einsteinTensor, scalarCurvature_gn hh hx, gaussianNormalMetric_eq, blk_zero_zero]
    ring
  rw [key, hRic0, hscal, htr, hnorm]
  simp only [hRicS, mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib, mul_sub,
    Finset.mul_sum, Finset.sum_sub_distrib]
  ring

/-- **Contracted Codazzi equation** (GR-23.5): `G(n, e_i) = h^{jk}(D_i K_{jk} − D_j K_{ki})`. -/
theorem einsteinTensor_normal_spatial (i : Fin n) :
    einsteinTensor (gaussianNormalMetric h) 0 i.succ (Fin.cons t y) =
      ∑ j, ∑ k, (h (Fin.cons t y))⁻¹ j k *
        (spatialCovDerivK h t i j k y - spatialCovDerivK h t j k i y) := by
  have hg := hh.isCoordMetric
  have r0 : riemann (gaussianNormalMetric h) 0 0 0 i.succ (Fin.cons t y) = 0 := by
    rw [riemann_zero_raise hh hx]
    have := hg.riemannLower_antisymm_first hx 0 0 0 i.succ
    linarith
  have r1 : ∀ m : Fin n, riemann (gaussianNormalMetric h) m.succ 0 m.succ i.succ (Fin.cons t y) =
      ∑ p, (h (Fin.cons t y))⁻¹ m p *
        (spatialCovDerivK h t i p m y - spatialCovDerivK h t m p i y) := fun m => by
    rw [riemann_succ_raise hh hx]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← codazzi_equation hh hx, riemann_zero_raise hh hx,
      hg.riemannLower_antisymm_first hx]
  rw [einsteinTensor, ricci, Fin.sum_univ_succ, r0, zero_add]
  simp only [r1, gaussianNormalMetric_eq, blk_zero_succ, mul_zero, sub_zero]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [spatialCovDerivK_symm hh hx i k j]

/-- **Hamiltonian constraint** (GR-23.6): with `G_{μν} = 8π T_{μν}` at the point and
`ρ = T_{00}`, `³R + K² − K_{ij}K^{ij} = 16π ρ`. -/
theorem hamiltonian_constraint (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hEinstein : ∀ μ ν, einsteinTensor (gaussianNormalMetric h) μ ν (Fin.cons t y) =
      8 * Real.pi * T μ ν) :
    scalarCurvature (sliceMetric h t) y + traceK h (Fin.cons t y) ^ 2 -
        normSqK h (Fin.cons t y) = 16 * Real.pi * T 0 0 := by
  rw [← einsteinTensor_normal_normal hh hx, hEinstein]
  ring

/-- **Momentum constraint** (GR-23.7): with `G_{μν} = 8π T_{μν}` at the point and
`j_i = −T_{0i}`, `h^{jk}(D_k K_{ji} − D_i K_{jk}) = 8π j_i`. -/
theorem momentum_constraint (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hEinstein : ∀ μ ν, einsteinTensor (gaussianNormalMetric h) μ ν (Fin.cons t y) =
      8 * Real.pi * T μ ν) (i : Fin n) :
    ∑ j, ∑ k, (h (Fin.cons t y))⁻¹ j k *
        (spatialCovDerivK h t k j i y - spatialCovDerivK h t i j k y) =
      8 * Real.pi * (-T 0 i.succ) := by
  have hG := einsteinTensor_normal_spatial hh hx i
  rw [hEinstein] at hG
  have swap : ∑ j, ∑ k, (h (Fin.cons t y))⁻¹ j k * spatialCovDerivK h t k j i y =
      ∑ j, ∑ k, (h (Fin.cons t y))⁻¹ j k * spatialCovDerivK h t j k i y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      rw [inv_symm' hh hx]
  simp only [mul_sub, Finset.sum_sub_distrib] at hG ⊢
  rw [swap]
  linarith

end Contract

/-- The FLRW spatial metric `a(t)² δ_{ij}` in three dimensions. -/
def flrw (a : ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (a (x 0) ^ 2) • 1

private lemma flrw_inv (a : ℝ → ℝ) {x : Fin 4 → ℝ} (hx : a (x 0) ≠ 0) :
    (flrw a x)⁻¹ = (a (x 0) ^ 2)⁻¹ • 1 := by
  refine Matrix.inv_eq_left_inv ?_
  rw [flrw, smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ (pow_ne_zero 2 hx), one_smul]

private lemma pd_zero_a_sq {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (c : ℝ) (x : Fin 4 → ℝ) :
    pd 0 (fun z : Fin 4 → ℝ => a (z 0) ^ 2 * c) x = 2 * a (x 0) * deriv a (x 0) * c := by
  have hA : HasFDerivAt (fun z : Fin 4 → ℝ => a (z 0))
      (deriv a (x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x :=
    ((ha.differentiable (by simp)) (x 0)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_apply 0 x)
  have hF := (hA.pow 2).mul_const c
  simp only [pd, hF.fderiv]
  simp
  ring

/-- Known answer: `K_{ij} = −a ȧ δ_{ij}`. -/
lemma flrw_extrinsicCurvature {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (i j : Fin 3)
    (x : Fin 4 → ℝ) :
    extrinsicCurvature (flrw a) i j x = -(a (x 0) * deriv a (x 0)) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  simp only [extrinsicCurvature, flrw, Matrix.smul_apply, smul_eq_mul]
  rw [pd_zero_a_sq ha]
  ring

/-- Known answer: `K = −3 ȧ / a`. -/
lemma flrw_traceK {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {x : Fin 4 → ℝ} (hx : a (x 0) ≠ 0) :
    traceK (flrw a) x = -3 * (deriv a (x 0) / a (x 0)) := by
  simp only [traceK, flrw_inv a hx, flrw_extrinsicCurvature ha, Matrix.smul_apply, smul_eq_mul]
  simp [Matrix.one_apply]
  field_simp

/-- Known answer: `K_{ij}K^{ij} = 3 ȧ² / a²`. -/
lemma flrw_normSqK {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {x : Fin 4 → ℝ} (hx : a (x 0) ≠ 0) :
    normSqK (flrw a) x = 3 * (deriv a (x 0) / a (x 0)) ^ 2 := by
  simp only [normSqK, flrw_inv a hx, flrw_extrinsicCurvature ha, Matrix.smul_apply, smul_eq_mul]
  simp [Matrix.one_apply]
  field_simp

/-- Where `a ≠ 0`. -/
private def flrwSet (a : ℝ → ℝ) : Set (Fin 4 → ℝ) := {x | a (x 0) ≠ 0}

private lemma flrw_family {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    IsSpatialMetricFamily (flrw a) (flrwSet a) where
  isOpen := isOpen_ne_fun (ha.continuous.comp (continuous_apply 0)) continuous_const
  symm x _ := by simp [flrw, Matrix.transpose_smul]
  isUnit_det x hx := by
    simp only [flrw, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (pow_ne_zero _ (pow_ne_zero 2 hx)).isUnit
  smooth i j := by
    simp only [flrw, Matrix.smul_apply, smul_eq_mul]
    have hp : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => x 0) := contDiff_pi.mp contDiff_id 0
    exact (((ha.comp hp).pow 2).mul contDiff_const).contDiffOn

/-- Known answer: the slices are flat, `³R = 0`. -/
private lemma flrw_slice_scalar (a : ℝ → ℝ) (t : ℝ) (y : Fin 3 → ℝ) :
    scalarCurvature (sliceMetric (flrw a) t) y = 0 := by
  have hc : sliceMetric (flrw a) t = fun _ => (a t ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    funext z
    simp [sliceMetric, flrw]
  rw [hc]
  exact scalarCurvature_eq_zero_of_riemann_eq_zero fun ρ σ μ ν => riemann_const _ ρ σ μ ν y

/-- With GR-23.4: `G_{00} = 3 (ȧ/a)²` for spatially flat FLRW. -/
theorem flrw_einstein_00 {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {t : ℝ} (ht : a t ≠ 0)
    (y : Fin 3 → ℝ) :
    einsteinTensor (gaussianNormalMetric (flrw a)) 0 0 (Fin.cons t y) =
      3 * (deriv a t / a t) ^ 2 := by
  have hx : (Fin.cons t y : Fin 4 → ℝ) ∈ flrwSet a := by simpa [flrwSet] using ht
  have hG := einsteinTensor_normal_normal (flrw_family ha) hx
  rw [flrw_slice_scalar, flrw_traceK ha (by simpa using ht), flrw_normSqK ha (by simpa using ht)]
    at hG
  simp only [Fin.cons_zero] at hG
  linarith

/-- With GR-23.6: the Friedmann equation `(ȧ/a)² = (8π/3) ρ`. -/
theorem flrw_friedmann {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {t : ℝ} (ht : a t ≠ 0)
    (y : Fin 3 → ℝ) (T : Matrix (Fin 4) (Fin 4) ℝ)
    (hEinstein : ∀ μ ν, einsteinTensor (gaussianNormalMetric (flrw a)) μ ν (Fin.cons t y) =
      8 * Real.pi * T μ ν) :
    (deriv a t / a t) ^ 2 = 8 * Real.pi / 3 * T 0 0 := by
  have hx : (Fin.cons t y : Fin 4 → ℝ) ∈ flrwSet a := by simpa [flrwSet] using ht
  have hH := hamiltonian_constraint (flrw_family ha) hx T hEinstein
  rw [flrw_slice_scalar, flrw_traceK ha (by simpa using ht), flrw_normSqK ha (by simpa using ht)]
    at hH
  simp only [Fin.cons_zero] at hH
  linarith

end Coelestis.GeneralRelativity
