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

/-- `∂f/∂t` at `p` for `f(t, s)`. -/
private lemma deriv_t_eq_fderiv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    deriv (fun τ => f (τ, p.2)) p.1 = fderiv ℝ f p (1, 0) := by
  have hl : HasDerivAt (fun τ : ℝ => (τ, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq p.1 hl rfl).deriv

private lemma deriv_s_eq_fderiv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    deriv (fun σ => f (p.1, σ)) p.2 = fderiv ℝ f p (0, 1) := by
  have hl : HasDerivAt (fun σ : ℝ => (p.1, σ)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id p.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq p.2 hl rfl).deriv

private lemma mixed_partials {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    deriv (fun τ => deriv (fun σ => f (τ, σ)) p.2) p.1 =
      deriv (fun σ => deriv (fun τ => f (τ, σ)) p.1) p.2 := by
  have hev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q :=
    (hf.eventually (by simp)).mono fun q hq => hq.differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hA : (fun q : ℝ × ℝ => deriv (fun σ => f (q.1, σ)) q.2) =ᶠ[𝓝 p]
      fun q => fderiv ℝ f q (0, 1) := hev.mono fun q hq => deriv_s_eq_fderiv hq
  have hB : (fun q : ℝ × ℝ => deriv (fun τ => f (τ, q.2)) q.1) =ᶠ[𝓝 p]
      fun q => fderiv ℝ f q (1, 0) := hev.mono fun q hq => deriv_t_eq_fderiv hq
  have hdA : DifferentiableAt ℝ (fun q => fderiv ℝ f q (0, 1)) p :=
    hd2.clm_apply (differentiableAt_const _)
  have hdB : DifferentiableAt ℝ (fun q => fderiv ℝ f q (1, 0)) p :=
    hd2.clm_apply (differentiableAt_const _)
  have h1 : deriv (fun τ => deriv (fun σ => f (τ, σ)) p.2) p.1 =
      fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1) := by
    have := deriv_t_eq_fderiv (hdA.congr_of_eventuallyEq hA)
    simp only at this
    rw [this, hA.fderiv_eq, fderiv_clm_apply hd2 (differentiableAt_const _)]
    simp
  have h2 : deriv (fun σ => deriv (fun τ => f (τ, σ)) p.1) p.2 =
      fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0) := by
    have := deriv_s_eq_fderiv (hdB.congr_of_eventuallyEq hB)
    simp only at this
    rw [this, hB.fderiv_eq, fderiv_clm_apply hd2 (differentiableAt_const _)]
    simp
  rw [h1, h2]
  exact hf.isSymmSndFDerivAt (by simp) _ _

private lemma clm_apply_eq_sum_pd (L : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    L v = ∑ m, v m * L (Pi.single m 1) := by
  conv_lhs => rw [show v = ∑ m, v m • (Pi.single m (1 : ℝ) : Fin n → ℝ) by
    ext j; simp [Pi.single_apply]]
  simp [map_sum, map_smul, smul_eq_mul]

private lemma fderiv_apply_eq_sum_pd (f : (Fin n → ℝ) → ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ f x v = ∑ m, v m * pd m f x := by
  rw [clm_apply_eq_sum_pd]; rfl

private lemma differentiableAt_line_t {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (fun τ => f (τ, p.2)) p.1 :=
  (hf.hasFDerivAt.comp_hasDerivAt_of_eq p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)) rfl).differentiableAt

private lemma differentiableAt_line_s {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (fun σ => f (p.1, σ)) p.2 :=
  (hf.hasFDerivAt.comp_hasDerivAt_of_eq p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) rfl).differentiableAt

/-- The `s`-partial of a `C²` function is differentiable. -/
private lemma differentiableAt_partial_s {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => deriv (fun σ => f (q.1, σ)) q.2) p := by
  have hev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q :=
    (hf.eventually (by simp)).mono fun q hq => hq.differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  exact (hd2.clm_apply (differentiableAt_const _)).congr_of_eventuallyEq
    (hev.mono fun q hq => deriv_s_eq_fderiv hq)

private lemma differentiableAt_partial_t {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => deriv (fun τ => f (τ, q.2)) q.1) p := by
  have hev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q :=
    (hf.eventually (by simp)).mono fun q hq => hq.differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  exact (hd2.clm_apply (differentiableAt_const _)).congr_of_eventuallyEq
    (hev.mono fun q hq => deriv_t_eq_fderiv hq)

/-- Chain rule along a `t`-curve for a Christoffel symbol. -/
private lemma hasDerivAt_christoffel_t {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin n → ℝ)}
    (hg : IsCoordMetric g U) {F : ℝ × ℝ → Fin n → ℝ} {p : ℝ × ℝ}
    (hFamily : ∀ k, DifferentiableAt ℝ (fun q => F q k) p) (hInChart : F p ∈ U) (k i j : Fin n) :
    HasDerivAt (fun τ => christoffel g k i j (F (τ, p.2)))
      (∑ m, tangentT F p m * pd m (christoffel g k i j) (F p)) p.1 := by
  have hc : HasDerivAt (fun τ => F (τ, p.2)) (tangentT F p) p.1 :=
    hasDerivAt_pi.2 fun m => (differentiableAt_line_t (hFamily m)).hasDerivAt
  have hΓ : DifferentiableAt ℝ (christoffel g k i j) (F p) :=
    differentiableAt_of_contDiffOn (hg.contDiffOn_christoffel k i j) hg.isOpen hInChart
  have := hΓ.hasFDerivAt.comp_hasDerivAt_of_eq p.1 hc rfl
  rw [fderiv_apply_eq_sum_pd] at this
  exact this

private lemma hasDerivAt_christoffel_s {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin n → ℝ)}
    (hg : IsCoordMetric g U) {F : ℝ × ℝ → Fin n → ℝ} {p : ℝ × ℝ}
    (hFamily : ∀ k, DifferentiableAt ℝ (fun q => F q k) p) (hInChart : F p ∈ U) (k i j : Fin n) :
    HasDerivAt (fun σ => christoffel g k i j (F (p.1, σ)))
      (∑ m, deviationJ F p m * pd m (christoffel g k i j) (F p)) p.2 := by
  have hc : HasDerivAt (fun σ => F (p.1, σ)) (deviationJ F p) p.2 :=
    hasDerivAt_pi.2 fun m => (differentiableAt_line_s (hFamily m)).hasDerivAt
  have hΓ : DifferentiableAt ℝ (christoffel g k i j) (F p) :=
    differentiableAt_of_contDiffOn (hg.contDiffOn_christoffel k i j) hg.isOpen hInChart
  have := hΓ.hasFDerivAt.comp_hasDerivAt_of_eq p.2 hc rfl
  rw [fderiv_apply_eq_sum_pd] at this
  exact this

private lemma sum3_rot (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma sum4_perm1 (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ b, ∑ i, ∑ a, ∑ j, f i j a b := calc
  ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ i, ∑ a, ∑ b, ∑ j, f i j a b :=
    Finset.sum_congr rfl fun i _ => sum3_rot (fun j a b => f i j a b)
  _ = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := sum3_rot (fun i a b => ∑ j, f i j a b)
  _ = ∑ b, ∑ i, ∑ a, ∑ j, f i j a b := sum3_rot (fun a b i => ∑ j, f i j a b)

private lemma sum4_perm2 (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ b, ∑ a, ∑ i, ∑ j, f i j a b := calc
  ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ i, ∑ a, ∑ b, ∑ j, f i j a b :=
    Finset.sum_congr rfl fun i _ => sum3_rot (fun j a b => f i j a b)
  _ = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := sum3_rot (fun i a b => ∑ j, f i j a b)
  _ = ∑ b, ∑ a, ∑ i, ∑ j, f i j a b := Finset.sum_comm

/-- **Commutator of covariant derivatives along the family**: `D_t D_s V − D_s D_t V = R(T, J) V`,
with components `R^ρ_{σμν} V^σ T^μ J^ν`. -/
theorem covDt_covDs_sub_covDs_covDt {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} (hg : IsCoordMetric g U) {F V : ℝ × ℝ → Fin n → ℝ} {p : ℝ × ℝ}
    (hFamily : ContDiffAt ℝ 2 F p) (hField : ContDiffAt ℝ 2 V p) (hInChart : F p ∈ U) :
    covDt g F (covDs g F V) p - covDs g F (covDt g F V) p =
      fun ρ => ∑ σ, ∑ μ, ∑ ν, riemann g ρ σ μ ν (F p) * V p σ * tangentT F p μ *
        deviationJ F p ν := by
  have hFk : ∀ k, ContDiffAt ℝ 2 (fun q => F q k) p := contDiffAt_pi.1 hFamily
  have hVk : ∀ k, ContDiffAt ℝ 2 (fun q => V q k) p := contDiffAt_pi.1 hField
  have dF : ∀ k, DifferentiableAt ℝ (fun q => F q k) p :=
    fun k => (hFk k).differentiableAt (by simp)
  have dV : ∀ k, DifferentiableAt ℝ (fun q => V q k) p :=
    fun k => (hVk k).differentiableAt (by simp)
  funext k
  have h1 : HasDerivAt (fun τ => covDs g F V (τ, p.2) k)
      (deriv (fun τ => deriv (fun σ => V (τ, σ) k) p.2) p.1 +
        ∑ i, ∑ j, (((∑ m, tangentT F p m * pd m (christoffel g k i j) (F p)) *
          deviationJ F p i + christoffel g k i j (F p) *
            deriv (fun τ => deriv (fun σ => F (τ, σ) i) p.2) p.1) * V p j +
          christoffel g k i j (F p) * deviationJ F p i *
            deriv (fun τ => V (τ, p.2) j) p.1)) p.1 :=
    (differentiableAt_line_t (differentiableAt_partial_s (hVk k))).hasDerivAt.add
      (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
        ((hasDerivAt_christoffel_t hg dF hInChart k i j).fun_mul
          (differentiableAt_line_t (differentiableAt_partial_s (hFk i))).hasDerivAt).fun_mul
          (differentiableAt_line_t (dV j)).hasDerivAt)
  have h2 : HasDerivAt (fun σ => covDt g F V (p.1, σ) k)
      (deriv (fun σ => deriv (fun τ => V (τ, σ) k) p.1) p.2 +
        ∑ i, ∑ j, (((∑ m, deviationJ F p m * pd m (christoffel g k i j) (F p)) *
          tangentT F p i + christoffel g k i j (F p) *
            deriv (fun σ => deriv (fun τ => F (τ, σ) i) p.1) p.2) * V p j +
          christoffel g k i j (F p) * tangentT F p i *
            deriv (fun σ => V (p.1, σ) j) p.2)) p.2 :=
    (differentiableAt_line_s (differentiableAt_partial_t (hVk k))).hasDerivAt.add
      (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
        ((hasDerivAt_christoffel_s hg dF hInChart k i j).fun_mul
          (differentiableAt_line_s (differentiableAt_partial_t (hFk i))).hasDerivAt).fun_mul
          (differentiableAt_line_s (dV j)).hasDerivAt)
  have hX : ∀ i, deriv (fun τ => deriv (fun σ => F (τ, σ) i) p.2) p.1 =
      deriv (fun σ => deriv (fun τ => F (τ, σ) i) p.1) p.2 := fun i => mixed_partials (hFk i)
  show deriv (fun τ => covDs g F V (τ, p.2) k) p.1 +
      ∑ i, ∑ j, christoffel g k i j (F p) * tangentT F p i * covDs g F V p j -
    (deriv (fun σ => covDt g F V (p.1, σ) k) p.2 +
      ∑ i, ∑ j, christoffel g k i j (F p) * deviationJ F p i * covDt g F V p j) = _
  rw [h1.deriv, h2.deriv, mixed_partials (hVk k)]
  simp only [hX, covDs, covDt]
  set T := tangentT F p
  set J := deviationJ F p
  have stepA : ∀ (A : ℝ) (Y : Fin n → ℝ),
      A + ∑ i, ∑ j, (((∑ m, T m * pd m (christoffel g k i j) (F p)) * J i +
          christoffel g k i j (F p) * Y i) * V p j +
          christoffel g k i j (F p) * J i * deriv (fun τ => V (τ, p.2) j) p.1) +
        ∑ i, ∑ j, christoffel g k i j (F p) * T i *
          (deriv (fun σ => V (p.1, σ) j) p.2 +
            ∑ a, ∑ b, christoffel g j a b (F p) * J a * V p b) -
      (A + ∑ i, ∑ j, (((∑ m, J m * pd m (christoffel g k i j) (F p)) * T i +
          christoffel g k i j (F p) * Y i) * V p j +
          christoffel g k i j (F p) * T i * deriv (fun σ => V (p.1, σ) j) p.2) +
        ∑ i, ∑ j, christoffel g k i j (F p) * J i *
          (deriv (fun τ => V (τ, p.2) j) p.1 +
            ∑ a, ∑ b, christoffel g j a b (F p) * T a * V p b)) =
      ∑ i, ∑ j, (∑ m, T m * pd m (christoffel g k i j) (F p)) * J i * V p j -
        ∑ i, ∑ j, (∑ m, J m * pd m (christoffel g k i j) (F p)) * T i * V p j +
        ∑ i, ∑ j, christoffel g k i j (F p) * T i *
            ∑ a, ∑ b, christoffel g j a b (F p) * J a * V p b -
        ∑ i, ∑ j, christoffel g k i j (F p) * J i *
            ∑ a, ∑ b, christoffel g j a b (F p) * T a * V p b := by
    intro A Y
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    ring
  rw [stepA]
  have P1 : ∑ i, ∑ j, (∑ m, T m * pd m (christoffel g k i j) (F p)) * J i * V p j =
      ∑ σ, ∑ μ, ∑ ν, pd μ (christoffel g k ν σ) (F p) * V p σ * T μ * J ν := by
    simp only [Finset.sum_mul]
    rw [sum3_rot]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have P2 : ∑ i, ∑ j, (∑ m, J m * pd m (christoffel g k i j) (F p)) * T i * V p j =
      ∑ σ, ∑ μ, ∑ ν, pd ν (christoffel g k μ σ) (F p) * V p σ * T μ * J ν := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have P3 : ∑ i, ∑ j, christoffel g k i j (F p) * T i *
        ∑ a, ∑ b, christoffel g j a b (F p) * J a * V p b =
      ∑ σ, ∑ μ, ∑ ν, ∑ l, christoffel g k μ l (F p) * christoffel g l ν σ (F p) *
        V p σ * T μ * J ν := by
    simp only [Finset.mul_sum]
    rw [sum4_perm1]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have P4 : ∑ i, ∑ j, christoffel g k i j (F p) * J i *
        ∑ a, ∑ b, christoffel g j a b (F p) * T a * V p b =
      ∑ σ, ∑ μ, ∑ ν, ∑ l, christoffel g k ν l (F p) * christoffel g l μ σ (F p) *
        V p σ * T μ * J ν := by
    simp only [Finset.mul_sum]
    rw [sum4_perm2]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [P1, P2, P3, P4]
  simp only [riemann, add_mul, sub_mul, Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

/-- **Torsion-freeness along the family**: `D_s T = D_t J`. -/
theorem covDs_tangentT_eq_covDt_deviationJ {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} (hg : IsCoordMetric g U) {F : ℝ × ℝ → Fin n → ℝ} {p : ℝ × ℝ}
    (hFamily : ContDiffAt ℝ 2 F p) (hInChart : F p ∈ U) :
    covDs g F (tangentT F) p = covDt g F (deviationJ F) p := by
  have hFk : ∀ k, ContDiffAt ℝ 2 (fun q => F q k) p := contDiffAt_pi.1 hFamily
  funext k
  simp only [covDs, covDt]
  have e : deriv (fun τ => deviationJ F (τ, p.2) k) p.1 =
      deriv (fun σ => tangentT F (p.1, σ) k) p.2 := mixed_partials (hFk k)
  rw [e, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [(hg.eventuallyEq_christoffel_symm hInChart k j i).eq_of_nhds]
  ring

/-- Covariant `t`-derivatives only see a field near the point. -/
lemma covDt_congr {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {F V W : ℝ × ℝ → Fin n → ℝ}
    {p : ℝ × ℝ} (h : V =ᶠ[𝓝 p] W) : covDt g F V p = covDt g F W p := by
  have hc : Tendsto (fun τ : ℝ => (τ, p.2)) (𝓝 p.1) (𝓝 p) :=
    ((continuous_id.prodMk continuous_const).tendsto p.1)
  have h' := hc.eventually h
  funext k
  simp only [covDt, h.self_of_nhds]
  congr 1
  exact Filter.EventuallyEq.deriv_eq (h'.mono fun τ hτ => by simp only [hτ])

lemma covDs_congr {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {F V W : ℝ × ℝ → Fin n → ℝ}
    {p : ℝ × ℝ} (h : V =ᶠ[𝓝 p] W) : covDs g F V p = covDs g F W p := by
  have hc : Tendsto (fun σ : ℝ => (p.1, σ)) (𝓝 p.2) (𝓝 p) :=
    ((continuous_const.prodMk continuous_id).tendsto p.2)
  have h' := hc.eventually h
  funext k
  simp only [covDs, h.self_of_nhds]
  congr 1
  exact Filter.EventuallyEq.deriv_eq (h'.mono fun σ hσ => by simp only [hσ])

lemma contDiffAt_tangentT {F : ℝ × ℝ → Fin n → ℝ} {p : ℝ × ℝ} (hFamily : ContDiffAt ℝ 3 F p) :
    ContDiffAt ℝ 2 (tangentT F) p := by
  refine contDiffAt_pi.2 fun k => ?_
  have hk : ContDiffAt ℝ 3 (fun q => F q k) p := contDiffAt_pi.1 hFamily k
  have hev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (fun q => F q k) q :=
    (hk.eventually (by simp)).mono fun q hq => hq.differentiableAt (by simp)
  exact ((hk.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).congr_of_eventuallyEq
    (hev.mono fun q hq => deriv_t_eq_fderiv hq)

/-- **Jacobi (geodesic deviation) equation** `D_t D_t J = −R(J, T) T` in a chart. -/
theorem jacobi_equation {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin n → ℝ)}
    (hg : IsCoordMetric g U) {F : ℝ × ℝ → Fin n → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hSmooth : ContDiffOn ℝ 3 F Ω) (hMaps : ∀ q ∈ Ω, F q ∈ U)
    (hGeodesic : ∀ q ∈ Ω, covDt g F (tangentT F) q = 0) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    covDt g F (covDt g F (deviationJ F)) p =
      fun ρ => -∑ σ, ∑ μ, ∑ ν, riemann g ρ σ μ ν (F p) * tangentT F p σ *
        deviationJ F p μ * tangentT F p ν := by
  have h3 : ∀ q ∈ Ω, ContDiffAt ℝ 3 F q := fun q hq => hSmooth.contDiffAt (hΩ.mem_nhds hq)
  have h2 : ∀ q ∈ Ω, ContDiffAt ℝ 2 F q := fun q hq => (h3 q hq).of_le (by norm_num)
  have hΩp : Ω ∈ 𝓝 p := hΩ.mem_nhds hp
  -- `D_t J = D_s T` near `p`
  have e1 : covDt g F (covDt g F (deviationJ F)) p = covDt g F (covDs g F (tangentT F)) p :=
    covDt_congr (Filter.eventually_of_mem hΩp fun q hq =>
      (covDs_tangentT_eq_covDt_deviationJ hg (h2 q hq) (hMaps q hq)).symm)
  -- `D_s D_t T = 0` since the curves are geodesics
  have e2 : covDs g F (covDt g F (tangentT F)) p = 0 := by
    rw [covDs_congr (W := fun _ => 0) (Filter.eventually_of_mem hΩp hGeodesic)]
    funext k
    simp [covDs]
  have hcomm := covDt_covDs_sub_covDs_covDt hg (h2 p hp) (contDiffAt_tangentT (h3 p hp))
    (hMaps p hp)
  rw [e2, sub_zero] at hcomm
  rw [e1, hcomm]
  funext ρ
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [riemann_antisymm_last g ρ σ μ ν]
  ring

end Coelestis.GeneralRelativity
